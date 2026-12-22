import Std.Sync.Mutex
import Loggers.Runtime.AsyncAppender
import Loggers.Runtime.DuplicateSuppression
import Loggers.Runtime.Lifecycle
import Loggers.Testkit

open Loggers
open Loggers.Runtime
open Loggers.Testkit
open Std.Time

namespace Test.DuplicateSuppression

private def fail (message : String) : IO α :=
  throw (IO.userError message)

private def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do fail message

private def expectEq [BEq α] [Repr α] (actual expected : α) (label : String) : IO Unit :=
  unless actual == expected do
    fail s!"{label}: expected {repr expected}, got {repr actual}"

private def waitTask (task : Task (Except IO.Error α)) : IO α := do
  match ← IO.wait task with
  | .ok value => pure value
  | .error error => throw error

private partial def waitUntil (condition : IO Bool) : IO Unit := do
  if ← condition then
    pure ()
  else
    waitUntil condition

private def expectError (action : IO Unit) (fragment : String) (label : String) : IO Unit := do
  match ← action.toBaseIO with
  | .ok () => fail s!"{label}: expected failure"
  | .error error =>
      expect ((toString error).contains fragment)
        s!"{label}: unexpected error: {error}"

private def timestampAt (nanoseconds : Nat) : Timestamp :=
  Timestamp.ofNanosecondsSinceUnixEpoch (.ofNat nanoseconds)

private def siteA : Provenance := {
  declaration := `Test.DuplicateSuppression.siteA
  module := `Test.DuplicateSuppression
}

private def siteB : Provenance := {
  declaration := `Test.DuplicateSuppression.siteB
  module := `Test.DuplicateSuppression
}

private def event
    (message : String)
    (timestamp : Timestamp := timestampAt 0)
    (logger : String := "suppression-test")
    (provenance : Provenance := siteA)
    (level : Level := .info)
    (cause : Option Cause := none)
    (context : List (String × LogValue) := [])
    (eventFields : List (String × LogValue) := []) : LogEvent := {
  timestamp
  level
  logger
  provenance
  message
  cause
  context
  «fields» := eventFields
}

private def messages (capture : Capture) : IO (Array String) := do
  return (← capture.events).map fun captured => captured.message

private def field? (logged : LogEvent) (name : String) : Option LogValue :=
  (logged.fields.find? fun field => field.1 == name).map (·.2)

private def expectPhase (logged : LogEvent) (phase label : String) : IO Unit :=
  expectEq (field? logged "suppressionPhase") (some (.str phase)) label

private def expectSuppressedCount (logged : LogEvent) (count : Nat) (label : String) : IO Unit :=
  expectEq (field? logged "suppressedCount") (some (.nat count)) label

private def captureSuppressor
    (options : DuplicateSuppressionOptions)
    (services : RuntimeServices := {}) : IO (DuplicateSuppressor × Capture) := do
  let capture ← Capture.new
  let child : StartedAppender := {
    name := "capture"
    append := capture.append
  }
  pure (← DuplicateSuppressor.start child services options, capture)

private def expectValidationError
    (options : DuplicateSuppressionOptions)
    (expected : DuplicateSuppressionConfigError)
    (label : String) : IO Unit :=
  match options.validate with
  | .error actual => expectEq actual expected label
  | .ok () => fail s!"{label}: expected validation failure"

private def testValidation : IO Unit := do
  expectValidationError
    { allowedPerWindow := 0 }
    .zeroAllowedPerWindow
    "zero allowance"
  expectValidationError
    { window := Duration.ofNanoseconds 0 }
    .nonPositiveWindow
    "zero window"
  expectValidationError
    { window := Duration.ofNanoseconds (-1) }
    .nonPositiveWindow
    "negative window"
  expectValidationError
    { capacity := 0 }
    .zeroCapacity
    "zero capacity"
  expectValidationError
    { stableFields := [""] }
    (.invalidStableField "")
    "invalid stable field"
  expectValidationError
    { stableFields := ["tenant", "tenant"] }
    (.duplicateStableField "tenant")
    "duplicate stable field"

  let child : StartedAppender := {
    name := "invalid"
    append := fun _ => pure ()
  }
  expectError
    (discard <| DuplicateSuppressor.start child (options := { capacity := 0 }))
    "capacity must be positive"
    "invalid start"

private def testStableKeySelection : IO Unit := do
  let (suppressor, capture) ← captureSuppressor {
    allowedPerWindow := 1
    window := Duration.ofNanoseconds 100
    capacity := 4
    stableFields := ["tenant"]
  }
  suppressor.append <| event "first"
    (context := [("requestId", .str "request-a")])
    (eventFields := [("tenant", .str "a"), ("attempt", .nat 1)])
  suppressor.append <| event "second"
    (timestamp := timestampAt 1)
    (context := [("requestId", .str "request-b")])
    (eventFields := [("tenant", .str "a"), ("attempt", .nat 2)])
  suppressor.append <| event "third"
    (timestamp := timestampAt 2)
    (context := [("requestId", .str "request-c")])
    (eventFields := [("tenant", .str "b"), ("attempt", .nat 2)])

  expectEq (← messages capture)
    #["first", "duplicate event suppression started", "third"]
    "stable-field key selection"
  let captured ← capture.events
  expectPhase captured[1]! "start" "suppression-start phase"
  let stats ← suppressor.stats
  expectEq stats.trackedKeys 2 "stable-field tracked keys"
  expectEq stats.admitted 2 "stable-field admissions"
  expectEq stats.suppressed 1 "context and nonallowlisted exclusion"
  suppressor.close

private def testStructuredKeys : IO Unit := do
  let nan := LogValue.float (Float.ofBits 0x7ff8000000000000)
  let otherNaN := LogValue.float (Float.ofBits 0xfff8000000000123)
  let nested (value : LogValue) :=
    LogValue.obj #[("items", .arr #[.nat 1, .obj #[("value", value)]])]
  let sample (value : LogValue) := event "sample" (eventFields := [("value", value)])
  for (left, right) in [(nan, nan), (nested nan, nested nan), (nan, otherNaN),
      (nested nan, nested otherNaN), (.float (-0.0), .float 0.0),
      (nested (.float 0.0), nested (.float (-0.0)))] do
    let (suppressor, _) ← captureSuppressor { stableFields := ["value"] }
    suppressor.append (sample left)
    suppressor.append (sample right)
    let stats ← suppressor.stats
    expectEq stats.trackedKeys 1 "canonical float key count"
    expectEq stats.admitted 1 "canonical float key admission"
    expectEq stats.suppressed 1 "canonical float key suppression"
    suppressor.close
  let (suppressor, _) ← captureSuppressor { stableFields := ["value"] }
  let distinct := [nan, .null, .nat 0, .float 0.0, .float (Float.ofBits 1),
    .float (Float.ofBits 0x7ff0000000000000), .float (Float.ofBits 0xfff0000000000000),
    nested nan, nested .null, nested (.float 0.0), .arr #[], .obj #[],
    .arr #[.arr #[], .nat 1], .arr #[.arr #[.nat 1]],
    .obj #[("a", .null), ("b", .null)], .obj #[("b", .null), ("a", .null)]]
  for value in distinct do
    suppressor.append (sample value)
  let stats ← suppressor.stats
  expectEq stats.trackedKeys distinct.length "distinct structured keys"
  expectEq stats.suppressed 0 "unrelated values remain distinct"
  suppressor.close

private def testTopLevelKeyDimensions : IO Unit := do
  let (suppressor, capture) ← captureSuppressor {
    allowedPerWindow := 1
    window := Duration.ofNanoseconds 100
    capacity := 8
  }
  suppressor.append <| event "base"
  suppressor.append <| event "logger" (timestamp := timestampAt 1) (logger := "other")
  suppressor.append <| event "provenance" (timestamp := timestampAt 2) (provenance := siteB)
  suppressor.append <| event "level" (timestamp := timestampAt 3) (level := .warn)
  suppressor.append <| event "cause-one" (timestamp := timestampAt 4)
    (cause := some { summary := "one", detail := some (.str "detail-a") })
  suppressor.append <| event "cause-two" (timestamp := timestampAt 5)
    (cause := some { summary := "two", detail := some (.str "detail-a") })
  suppressor.append <| event "same-cause-summary" (timestamp := timestampAt 6)
    (cause := some { summary := "two", detail := some (.str "detail-b") })

  expectEq (← messages capture) #[
    "base", "logger", "provenance", "level", "cause-one", "cause-two",
    "duplicate event suppression started"
  ] "top-level key dimensions"
  let stats ← suppressor.stats
  expectEq stats.trackedKeys 6 "top-level tracked keys"
  expectEq stats.admitted 6 "top-level distinct admissions"
  expectEq stats.suppressed 1 "cause-detail exclusion"
  suppressor.close

private def testWindowThresholdAndResumption : IO Unit := do
  let (suppressor, capture) ← captureSuppressor {
    allowedPerWindow := 2
    window := Duration.ofNanoseconds 10
    capacity := 2
  }
  suppressor.append <| event "first" (timestamp := timestampAt 0)
  suppressor.append <| event "second" (timestamp := timestampAt 1)
  suppressor.append <| event "third" (timestamp := timestampAt 2)
  suppressor.append <| event "fourth" (timestamp := timestampAt 3)
  suppressor.append <| event "resumed" (timestamp := timestampAt 10)

  expectEq (← messages capture) #[
    "first",
    "second",
    "duplicate event suppression started",
    "duplicate event suppression summary",
    "resumed"
  ] "threshold and timestamp window"
  let captured ← capture.events
  expectPhase captured[2]! "start" "first denial marker"
  expectPhase captured[3]! "resumed" "resumption phase"
  expectSuppressedCount captured[3]! 2 "resumption count"
  let stats ← suppressor.stats
  expectEq stats.admitted 3 "window admissions"
  expectEq stats.suppressed 2 "window suppressions"
  expectEq stats.suppressionStarts 1 "single suppression-start record"
  expectEq stats.summaries 1 "resumption summary count"
  suppressor.close

private def testDeterministicLruEviction : IO Unit := do
  let (suppressor, capture) ← captureSuppressor {
    allowedPerWindow := 1
    window := Duration.ofNanoseconds 100
    capacity := 2
    stableFields := ["key"]
  }
  let keyed (message key : String) (time : Nat) :=
    event message (timestamp := timestampAt time) (eventFields := [("key", .str key)])
  suppressor.append <| keyed "a" "a" 0
  suppressor.append <| keyed "b" "b" 1
  suppressor.append <| keyed "a-duplicate" "a" 2
  suppressor.append <| keyed "c" "c" 3
  suppressor.append <| keyed "b-again" "b" 4

  expectEq (← messages capture) #[
    "a",
    "b",
    "duplicate event suppression started",
    "c",
    "duplicate event suppression summary",
    "b-again"
  ] "deterministic LRU delivery"
  let captured ← capture.events
  expectPhase captured[4]! "evicted" "eviction summary phase"
  expectSuppressedCount captured[4]! 1 "eviction summary count"
  let stats ← suppressor.stats
  expectEq stats.trackedKeys 2 "bounded table size"
  expectEq stats.evictions 2 "LRU eviction count"
  expectEq stats.summaries 1 "eviction summary counter"
  suppressor.close

private def testRecencyAcrossWindows : IO Unit := do
  let (suppressor, capture) ← captureSuppressor {
    window := Duration.ofNanoseconds 10
    capacity := 2
  }
  let log (logger : String) (time : Nat) := suppressor.append (event logger (timestampAt time) logger)
  log "a" 10
  log "a" 19
  log "b" 30
  log "b" 31
  -- Resuming at the exact boundary promotes a, even though b has a later timestamp.
  log "a" 20
  log "c" 21
  log "a" 15
  log "c" 22
  log "a" 14
  suppressor.close
  let summaries := (← capture.events).filter fun e => (field? e "suppressedCount").isSome
  expectEq (summaries.map (·.logger)) #["a", "b", "c", "a"] "summary access order"
  expectEq (summaries.map (·.timestamp)) (#[20, 21, 22, 14].map timestampAt) "summary timestamps"
  expectPhase summaries[0]! "resumed" "expired key retained"
  expectPhase summaries[1]! "evicted" "least recent key evicted"
  expectSuppressedCount summaries[3]! 2 "backdated denials in the reset window"
  let stats ← suppressor.stats
  expectEq stats.evictions 1 "window resets do not evict"
  expectEq stats.summaries 4 "resumed, evicted and closed summaries"

private def testConcurrentCloseAndFinalCounts : IO Unit := do
  let capture ← Capture.new
  let closeGate ← Gate.new
  let closeCalls ← IO.mkRef 0
  let child : StartedAppender := {
    name := "close"
    append := capture.append
    close := do
      closeCalls.modify (· + 1)
      closeGate.enter
  }
  let suppressor ← DuplicateSuppressor.start child (options := {
    allowedPerWindow := 1
    window := Duration.ofNanoseconds 100
    capacity := 2
    stableFields := ["key"]
  })
  let keyed (message key : String) (time : Nat) :=
    event message (timestamp := timestampAt time) (eventFields := [("key", .str key)])
  suppressor.append <| keyed "a" "a" 0
  suppressor.append <| keyed "a-denied-one" "a" 1
  suppressor.append <| keyed "a-denied-two" "a" 2
  suppressor.append <| keyed "b" "b" 3
  suppressor.append <| keyed "b-denied" "b" 4

  let closeOne ← IO.asTask suppressor.close
  let closeTwo ← IO.asTask suppressor.close
  closeGate.waitEntered
  expect (!(← IO.hasFinished closeOne)) "owner close returned before child retirement"
  expect (!(← IO.hasFinished closeTwo)) "concurrent close did not await shared result"
  expectEq (← messages capture) #[
    "a",
    "duplicate event suppression started",
    "b",
    "duplicate event suppression started",
    "duplicate event suppression summary",
    "duplicate event suppression summary"
  ] "final close summaries"
  let captured ← capture.events
  expectPhase captured[4]! "closed" "LRU close-summary phase"
  expectSuppressedCount captured[4]! 2 "LRU close-summary count"
  expectPhase captured[5]! "closed" "MRU close-summary phase"
  expectSuppressedCount captured[5]! 1 "MRU close-summary count"

  closeGate.release
  discard <| waitTask closeOne
  discard <| waitTask closeTwo
  suppressor.close
  expectEq (← closeCalls.get) 1 "exact child close"
  expectEq (← (suppressor.stats)).phase .closed "closed phase"
  expectEq (← (suppressor.stats)).trackedKeys 0 "closed table cleared"
  expectEq (← messages capture).size 6 "idempotent final summaries"

private def testFailedCloseResult : IO Unit := do
  let closeCalls ← IO.mkRef 0
  let diagnosticCalls ← IO.mkRef 0
  let services : RuntimeServices := {
    diagnostic := fun _ => diagnosticCalls.modify (· + 1)
  }
  let child : StartedAppender := {
    name := "failed-close"
    append := fun _ => pure ()
    close := do
      closeCalls.modify (· + 1)
      throw (IO.userError "close failed")
  }
  let suppressor ← DuplicateSuppressor.start child services
  expectError suppressor.close "close failed" "first failed close"
  expectError suppressor.close "close failed" "repeated failed close"
  let stats ← suppressor.stats
  expectEq stats.phase .failed "failed close phase"
  expectEq stats.closeFailures 1 "failed close counter"
  expectEq (← closeCalls.get) 1 "shared failed close result"
  expectEq (← diagnosticCalls.get) 0 "explicit close failure diagnostics"

private def testFailedQuiescenceStillCloses : IO Unit := do
  let quiesceCalls ← IO.mkRef 0
  let closeCalls ← IO.mkRef 0
  let child : StartedAppender := {
    name := "failed-quiesce"
    append := fun _ => pure ()
    quiesce := do
      quiesceCalls.modify (· + 1)
      throw (IO.userError "quiesce failed")
    close := closeCalls.modify (· + 1)
  }
  let suppressor ← DuplicateSuppressor.start child
  expectError suppressor.close "quiesce failed" "suppressor quiesce failure"
  expectError suppressor.close "quiesce failed" "repeated suppressor quiesce failure"
  expectEq (← quiesceCalls.get) 1 "suppressor exact failed quiesce"
  expectEq (← closeCalls.get) 1 "suppressor close after quiesce failure"
  let stats ← suppressor.stats
  expectEq stats.phase .failed "suppressor quiesce-failed phase"
  expectEq stats.closeFailures 1 "suppressor quiesce-failed counter"

private def testFailedFlushResult : IO Unit := do
  let diagnosticCalls ← IO.mkRef 0
  let services : RuntimeServices := {
    diagnostic := fun _ => diagnosticCalls.modify (· + 1)
  }
  let child : StartedAppender := {
    name := "failed-flush"
    append := fun _ => pure ()
    flush := throw (IO.userError "flush failed")
  }
  let suppressor ← DuplicateSuppressor.start child services
  expectError suppressor.flush "flush failed" "explicit failed flush"
  expectEq (← suppressor.stats).flushFailures 1 "failed flush counter"
  expectEq (← diagnosticCalls.get) 0 "explicit flush failure diagnostics"
  suppressor.close

private def testNonrecursiveDiagnostics : IO Unit := do
  let diagnosticCalls ← IO.mkRef 0
  let services : RuntimeServices := {
    diagnostic := fun diagnostic => do
      diagnosticCalls.modify (· + 1)
      throw <| IO.userError s!"diagnostic rejected: {diagnostic.message}"
  }
  let child : StartedAppender := {
    name := "failing-child"
    append := fun _ => throw (IO.userError "append failed")
  }
  let suppressor ← DuplicateSuppressor.start child services (options := {
    allowedPerWindow := 1
    window := Duration.ofNanoseconds 100
    capacity := 1
  })
  suppressor.append <| event "first"
  suppressor.append <| event "denied" (timestamp := timestampAt 1)
  suppressor.close
  let stats ← suppressor.stats
  expectEq stats.childFailures 3 "isolated child failures"
  expectEq (← diagnosticCalls.get) 3 "nonrecursive diagnostic count"
  expectEq stats.phase .closed "append failures do not fail lifecycle"

private def testBlockingAsyncComposition : IO Unit := do
  let gate ← Gate.new
  let capture ← Capture.new
  let terminal : StartedAppender := {
    name := "blocking-terminal"
    append := fun logged => do
      if logged.message == "first" then gate.enter
      capture.append logged
  }
  let async ← AsyncAppender.start terminal
    (options := { capacity := 1, overflowPolicy := .block })
  let suppressor ← DuplicateSuppressor.start async.asStarted (options := {
    allowedPerWindow := 100
    window := Duration.ofNanoseconds 100
    capacity := 1
  })
  suppressor.append <| event "first"
  gate.waitEntered
  suppressor.append <| event "second" (timestamp := timestampAt 1)
  let producer ← IO.asTask (do
    suppressor.append <| event "third" (timestamp := timestampAt 2)) .dedicated
  waitUntil do
    let stats ← async.stats
    pure (stats.offered == 3)
  expect (!(← IO.hasFinished producer)) "producer did not block at full async child"

  let closer ← IO.asTask suppressor.close
  expect (!(← IO.hasFinished closer)) "close crossed the blocked terminal child"
  gate.release
  discard <| waitTask producer
  discard <| waitTask closer
  expectEq (← messages capture) #["first", "second", "third"] "async close drain"
  expectEq (← async.stats).rejected 0 "retained child admission"
  expectEq (← suppressor.stats).childFailures 0 "retained child delivery accounting"
  expectEq (← suppressor.stats).phase .closed "composed close phase"

private def testCloseWaitsForInFlightDelivery : IO Unit := do
  let appendGate ← Gate.new
  let closeGate ← Gate.new
  let childCloseEntered ← IO.Promise.new
  let child : StartedAppender := {
    name := "in-flight"
    append := fun _ => appendGate.enter
    close := do
      childCloseEntered.resolve ()
      closeGate.enter
  }
  let suppressor ← DuplicateSuppressor.start child (options := {
    allowedPerWindow := 2
    window := Duration.ofNanoseconds 100
    capacity := 1
  })
  let producer ← IO.asTask (suppressor.append <| event "in-flight") .dedicated
  appendGate.waitEntered
  let closer ← IO.asTask suppressor.close .dedicated
  waitUntil do
    pure ((← suppressor.stats).phase == DuplicateSuppressionPhase.closing)
  expect (!(← IO.hasFinished closer)) "close returned before an in-flight delivery finished"
  expect (!(← childCloseEntered.isResolved))
    "child close started before an in-flight delivery finished"
  appendGate.release
  discard <| waitTask producer
  closeGate.waitEntered
  closeGate.release
  discard <| waitTask closer
  expectEq (← suppressor.stats).phase .closed "in-flight close phase"

private def testCloseSummaryFencesFullAsyncChild (policy : OverflowPolicy) (filtered : Bool) : IO Unit := do
  let gate ← Gate.new
  let capture ← Capture.new
  let terminal : StartedAppender := {
    name := "terminal-summary"
    append := fun logged => do
      if logged.message == "first" then gate.enter
      capture.append logged
  }
  let async ← AsyncAppender.start terminal
    (options := { capacity := 1, overflowPolicy := policy })
  let child := if filtered then async.asStarted.withFilter (.constant .neutral) else async.asStarted
  let suppressor ← DuplicateSuppressor.start child (options := {
    allowedPerWindow := 1
    window := Duration.ofNanoseconds 100
    capacity := 1
  })
  suppressor.append <| event "first"
  gate.waitEntered
  suppressor.append <| event "second" (timestamp := timestampAt 1)
  suppressor.append <| event "third" (timestamp := timestampAt 2)
  expectEq (← async.stats).queued 1 "child queue full before close"
  let closer ← IO.asTask suppressor.close .dedicated
  -- Ordinary admission of a terminal record would block or drop it here.
  waitUntil do
    let stats ← async.stats
    pure (stats.phase == .closing || stats.offered > 2)
  let fenced ← async.stats
  expect (!(← IO.hasFinished closer)) "close crossed a blocked terminal child"
  gate.release
  discard <| waitTask closer
  expectEq fenced.phase .closing "full child fenced before release"
  expectEq fenced.queuedTerminal 1 "terminal summary outside ordinary capacity"
  expectEq fenced.offered 2 "terminal summary bypassed ordinary admission"
  expectEq fenced.droppedNewest 0 "terminal summary was not dropped"
  expectEq (← messages capture) #[
    "first",
    "duplicate event suppression started",
    "duplicate event suppression summary"
  ] "terminal close summary delivery"
  let captured ← capture.events
  expectPhase captured[2]! "closed" "terminal close summary phase"
  expectSuppressedCount captured[2]! 2 "terminal close summary count"
  let asyncStats ← async.stats
  expectEq asyncStats.phase .closed "terminal async close phase"
  expectEq asyncStats.delivered 2 "normal async delivery count"
  expectEq asyncStats.terminalAdmitted 1 "terminal async admission count"
  expectEq asyncStats.terminalDelivered 1 "terminal async delivery count"

private def testAppenderDecoration : IO Unit := do
  let capture ← Capture.new
  let spec := (AppenderSpec.custom "decorated" fun _ => pure {
    append := capture.append
  }).suppressDuplicates {
    allowedPerWindow := 1
    window := Duration.ofNanoseconds 100
    capacity := 1
  }
  let appender ← spec.start {}
  appender.append <| event "first"
  appender.append <| event "second" (timestamp := timestampAt 1)
  appender.close
  expectEq (← messages capture) #[
    "first",
    "duplicate event suppression started",
    "duplicate event suppression summary"
  ] "appender-spec decoration"
  let captured ← capture.events
  expectPhase captured[2]! "closed" "decorator final summary"
  expectSuppressedCount captured[2]! 1 "decorator final count"

private def testFilteredChildClose : IO Unit := do
  let capture ← Capture.new
  let child : StartedAppender := { name := "filtered", append := capture.append }
  let suppressor ← DuplicateSuppressor.start (child.withFilters #[.constant .deny])
  suppressor.append (event "first")
  suppressor.append (event "denied")
  suppressor.close
  expectEq (← messages capture) #["duplicate event suppression summary"]
    "a child filter dropped the owner close summary"

private def testFilteredChildSummaryFailure : IO Unit := do
  let diagnostics ← IO.mkRef ([] : List Diagnostic)
  let closeCalls ← IO.mkRef 0
  let failure := IO.userError "final summary failed"
  let child : StartedAppender := {
    name := "filtered"
    append := fun logged => do
      if field? logged "suppressionPhase" == some (.str "closed") then throw failure
    close := closeCalls.modify (· + 1)
  }
  let suppressor ← DuplicateSuppressor.start (child.withFilters #[.constant .neutral]) {
    diagnostic := fun diagnostic => diagnostics.modify (diagnostic :: ·)
  }
  suppressor.append (event "first")
  suppressor.append (event "denied")
  suppressor.close
  let stats ← suppressor.stats
  expectEq stats.phase .closed "summary failure shutdown"
  expectEq stats.childFailures 1 "summary append failure count"
  expectEq stats.closeFailures 0 "summary close failure count"
  expectEq (← closeCalls.get) 1 "child close after summary failure"
  expectEq (← diagnostics.get)
    [{ component := child.name, operation := .append, message := toString failure }]
    "summary append diagnostic"

private def testSequentialSummaryAndCloseFailures : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let base := AppenderSpec.custom "sequential" fun _ => pure {
    append := fun logged => do
      if field? logged "suppressionPhase" == some (.str "closed") then fail "summary failed"
    close := fail "close failed"
  }
  let suppressed := base.suppressDuplicates { allowedPerWindow := 1 }
  for spec in [suppressed, suppressed.async] do
    let runtime ← ({
      appenders := #[spec]
      services := { diagnostic := fun d => reports.modify (·.push d) }
    } : Loggers.LogConfig).start
    runtime.core.sink (event "first")
    runtime.core.sink (event "duplicate")
    let .error (.userError "close failed") ← runtime.close.toBaseIO
      | fail "the final summary masked the child close failure"
    expectEq (← reports.swap #[]) #[
      { component := base.name, operation := .append, message := "summary failed" },
      { component := base.name, operation := .close, message := "close failed" }
    ] "sequential summary and child close failures report independently"

private def testSuppressedSummaryReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let spec := AppenderSpec.custom "cached" fun _ => pure {
    append := fun _ => pure ()
    flush := throw IO.Error.unexpectedEof
  }
  let cached ← spec.start owner
  let .error .unexpectedEof ← (owner.withDiagnosticsSuppressed cached.close).toBaseIO
    | fail "expected a suppressed serialized flush failure"
  let child : StartedAppender := {
    name := "sequential"
    append := fun logged => do
      if field? logged "suppressionPhase" == some (.str "closed") then cached.flush
    -- The independent close throws the same error to expose any leaked replay.
    close := throw IO.Error.unexpectedEof
  }
  let suppressor ← DuplicateSuppressor.start child owner
  suppressor.append (event "first")
  suppressor.append (event "duplicate")
  let close := owner.withFailureReporting #[suppressor.asStarted] child.name .close suppressor.close
  let .error .unexpectedEof ← close.toBaseIO | fail "lost the independent close failure"
  let stats ← suppressor.stats
  expectEq stats.childFailures 1 "suppressed summary failure counted"
  expectEq stats.closeFailures 1 "independent child close failure counted"
  expectEq (← reports.get)
    #[{ component := child.name, operation := .close, message := toString IO.Error.unexpectedEof }]
    "only the independent close failure reports"

private def testForwardedTerminalJoin : IO Unit := do
  let busy ← Gate.new
  let hook ← Gate.new
  let cleanup ← Gate.new
  let reports ← IO.mkRef (#[] : Array (DiagnosticOperation × String))
  let owner ← ({ diagnostic := fun d => do
    reports.modify (·.push (d.operation, d.message))
    if d.operation == .append then hook.enter
  } : RuntimeServices).activate
  let child ← StartedAppender.serialized "sink" {
    append := fun _ => pure ()
    close := cleanup.enter *> fail "cleanup failed"
  }
  let inner ← AsyncAppender.start child owner
  let suppressor ← DuplicateSuppressor.start inner.asStarted owner
  let forwarding : StartedAppender := { name := "forwarding", append := fun _ => busy.enter }
  let outer ← AsyncAppender.start (forwarding.withTerminalBatch suppressor.closeAfter) owner
  try
    expectEq (← outer.offer (event "block")) .admitted "defer forwarded close"
    busy.waitEntered
    expect (← inner.requestFailure (IO.userError "fault")) "inner worker rejected failure"
    hook.waitEntered
    let closing ← IO.asTask (outer.closeAfter #[event "terminal"]) .dedicated
    waitUntil do return (← outer.stats).queuedTerminal == 1
    hook.release
    cleanup.waitEntered
    -- The callback cannot finish until the already failing inner worker retires.
    busy.release
    waitUntil do return (← suppressor.stats).phase == .closing
    cleanup.release
    expectError (waitTask closing) "fault" "forwarded close joined the failed worker"
    expectEq (← reports.get) #[(.append, "asynchronous worker failed: fault"), (.close, "cleanup failed")]
      "forwarded terminal close suppressed independent worker cleanup"
  finally
    hook.release
    busy.release
    cleanup.release
    discard <| outer.close.toBaseIO
    discard <| inner.close.toBaseIO

private def testQueuedSummaryHook (forwardEmpty : Bool) : IO Unit := do
  let hook ← Gate.new
  let busy ← Gate.new
  let deferClose ← Gate.new
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.message) } : RuntimeServices).activate
  let report (message : String) := owner.report { component := "sink", operation := .append, message }
  let inner ← AsyncAppender.start {
    name := "sink"
    append := fun logged => if logged.message == "first" then busy.enter else report logged.message
    close := report "retired"
  } owner
  let suppressor ← DuplicateSuppressor.start inner.asStarted owner
  let forwarding := { suppressor.asStarted with append := fun _ => deferClose.enter }
  let outer ← AsyncAppender.start
    (if forwardEmpty then forwarding.withTerminalBatch suppressor.closeAfter else forwarding) owner
  try
    suppressor.append (event "first")
    busy.waitEntered
    suppressor.append (event "duplicate")
    discard <| outer.offer (event "block")
    deferClose.waitEntered
    let reporting := { owner with diagnostic := fun _ => hook.enter }
    let task ← IO.asTask (reporting.report {
      component := "hook", operation := .append, message := "original"
    }) .dedicated
    hook.waitEntered
    let closing ← IO.asTask (if forwardEmpty then outer.close else outer.closeAfter #[event "terminal"])
      .dedicated
    waitUntil do return (← outer.stats).phase == .closing
    hook.release
    waitTask task
    -- The summary crosses a second queue after the hook expires, even when
    -- a custom callback forwarded an empty batch to the suppressor.
    let count := if forwardEmpty then 1 else 2
    deferClose.release
    waitUntil do return (← inner.stats).queuedTerminal == count
    expect (!(← owner.diagnosticsSuppressed)) "terminal handoff held a hook while joining the child"
    busy.release
    waitTask closing
    expectEq (← inner.stats).terminalDelivered count "summary and any upstream terminal record delivered"
    expectEq (← reports.get) #["duplicate event suppression started", "retired"]
      "the earlier queued event and child close keep their own reporting decisions"
  finally
    hook.release
    deferClose.release
    busy.release
    outer.close

def runAll : IO Unit := do
  testValidation
  testStableKeySelection
  testStructuredKeys
  testTopLevelKeyDimensions
  testWindowThresholdAndResumption
  testDeterministicLruEviction
  testRecencyAcrossWindows
  testConcurrentCloseAndFinalCounts
  testFailedCloseResult
  testFailedQuiescenceStillCloses
  testFailedFlushResult
  testNonrecursiveDiagnostics
  testBlockingAsyncComposition
  testCloseWaitsForInFlightDelivery
  testCloseSummaryFencesFullAsyncChild .block false
  testCloseSummaryFencesFullAsyncChild .dropNewest true
  testCloseSummaryFencesFullAsyncChild .block true
  testAppenderDecoration
  testFilteredChildClose
  testFilteredChildSummaryFailure
  testSequentialSummaryAndCloseFailures
  testSuppressedSummaryReplay
  testQueuedSummaryHook false
  testQueuedSummaryHook true
  testForwardedTerminalJoin
  expectEq (← Internal.diagnosticLinkCount) 0 "duplicate suppressor suite leaked diagnostic links"
  expect (← Internal.diagnosticViewsEmpty) "duplicate suppressor suite leaked views or routes"

end Test.DuplicateSuppression

def main : IO Unit :=
  Test.DuplicateSuppression.runAll
