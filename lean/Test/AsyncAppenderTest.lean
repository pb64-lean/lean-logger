import Std.Sync.Mutex
import Loggers.Runtime.AsyncAppender
import Loggers.Runtime.DuplicateSuppression
import Loggers.Runtime.Lifecycle
import Loggers.Testkit

open Loggers
open Loggers.Runtime
open Loggers.Testkit

namespace Test.AsyncAppender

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

private def event (message : String) : LogEvent :=
  { timestamp := 0
    level := .info
    logger := "async-test"
    provenance := {
      declaration := `Test.AsyncAppender.event
      module := `Test.AsyncAppender
    }
    message }

private def messages (capture : Capture) : IO (Array String) := do
  return (← capture.events).map fun captured => captured.message

private def testCapacityValidation : IO Unit := do
  match ({ capacity := 0 } : AsyncOptions).validate with
  | .error .zeroCapacity => pure ()
  | .ok () => fail "zero capacity validation: expected rejection"
  let child : StartedAppender := {
    name := "invalid"
    append := fun _ => pure ()
  }
  expectError
    (discard <| AsyncAppender.start child (options := { capacity := 0 }))
    "capacity must be positive"
    "zero-capacity start"

private def startGated
    (policy : OverflowPolicy) : IO (AsyncAppender × Gate × Capture) := do
  let gate ← Gate.new
  let capture ← Capture.new
  let child : StartedAppender := {
    name := "overflow"
    append := fun logged => do
      if logged.message == "first" then gate.enter
      capture.append logged
  }
  let appender ← AsyncAppender.start child
    (options := { capacity := 1, overflowPolicy := policy })
  pure (appender, gate, capture)

private def testDropNewest : IO Unit := do
  let (appender, gate, capture) ← startGated .dropNewest
  expectEq (← appender.offer (event "first")) .admitted "first admission"
  gate.waitEntered
  expectEq (← appender.offer (event "second")) .admitted "second admission"
  expectEq (← appender.offer (event "third")) .droppedNewest "drop-newest admission"
  gate.release
  appender.flush
  expectEq (← messages capture) #["first", "second"] "drop-newest delivery"
  let stats ← appender.stats
  expectEq stats.offered 3 "drop-newest offered"
  expectEq stats.admitted 2 "drop-newest admitted"
  expectEq stats.delivered 2 "drop-newest delivered"
  expectEq stats.droppedNewest 1 "drop-newest counter"
  appender.close

private def testDropOldest : IO Unit := do
  let (appender, gate, capture) ← startGated .dropOldest
  expectEq (← appender.offer (event "first")) .admitted "first admission"
  gate.waitEntered
  expectEq (← appender.offer (event "second")) .admitted "second admission"
  expectEq (← appender.offer (event "third")) .admittedAfterDropOldest
    "drop-oldest admission"
  gate.release
  appender.flush
  expectEq (← messages capture) #["first", "third"] "drop-oldest delivery"
  let stats ← appender.stats
  expectEq stats.offered 3 "drop-oldest offered"
  expectEq stats.admitted 3 "drop-oldest admitted"
  expectEq stats.delivered 2 "drop-oldest delivered"
  expectEq stats.droppedOldest 1 "drop-oldest counter"
  appender.close

private def testDropOldestRespectsFlushFence : IO Unit := do
  let gate ← Gate.new
  let operations ← Std.Mutex.new (#[] : Array String)
  let record (operation : String) : IO Unit :=
    operations.atomically do modify (·.push operation)
  let child : StartedAppender := {
    name := "flush-fenced-overflow"
    append := fun logged => do
      if logged.message == "first" then gate.enter
      record s!"append:{logged.message}"
    flush := record "flush"
  }
  let appender ← AsyncAppender.start child
    (options := { capacity := 1, overflowPolicy := .dropOldest })
  expectEq (← appender.offer (event "first")) .admitted "fence first admission"
  gate.waitEntered
  expectEq (← appender.offer (event "A")) .admitted "fence protected admission"
  let flushing ← IO.asTask appender.flush
  waitUntil do
    let stats ← appender.stats
    pure (stats.pendingFlushes == 1)
  expectEq (← appender.offer (event "C")) .droppedNewest
    "flush-fenced drop-oldest admission"
  let beforeRelease ← appender.stats
  expectEq beforeRelease.droppedNewest 1 "flush-fenced newest counter"
  expectEq beforeRelease.droppedOldest 0 "flush-fenced oldest counter"
  gate.release
  discard <| waitTask flushing
  expectEq (← operations.atomically get) #["append:first", "append:A", "flush"]
    "flush fence preserves earlier event"
  appender.close

private def testLargeFencedEviction : IO Unit := do
  let capacity := 131072
  let gate ← Gate.new
  let delivered ← IO.mkRef 0
  let markers ← IO.mkRef (#[] : Array (String × Nat))
  let mark (name : String) : IO Unit := do
    let index ← delivered.get
    markers.modify (·.push (name, index))
  let child : StartedAppender := {
    name := "large-fenced-queue"
    append := fun logged => do
      if logged.message == "blocked" then gate.enter
      if logged.message != "retained" then mark logged.message
      delivered.modify (· + 1)
    flush := mark "flush"
  }
  let appender ← AsyncAppender.start child (options := { capacity, overflowPolicy := .dropOldest })
  expectEq (← appender.offer (event "blocked")) .admitted "large queue worker admission"
  gate.waitEntered
  expectEq (← appender.offer (event "protected")) .admitted "large queue fenced admission"
  let flushing ← IO.asTask appender.flush .dedicated
  waitUntil do pure ((← appender.stats).pendingFlushes == 1)
  expectEq (← appender.offer (event "evict")) .admitted "oldest unfenced admission"
  let retained := event "retained"
  for _ in [:capacity - 2] do
    expectEq (← appender.offer retained) .admitted "filling the large queue"
  expectEq (← appender.offer (event "last")) .admittedAfterDropOldest "large queue overflow"
  let full ← appender.stats
  expectEq full.queued capacity "large queue stays bounded"
  expectEq full.pendingFlushes 1 "large queue retains its barrier"
  expectEq full.droppedOldest 1 "large queue evicts one event"
  expectEq full.droppedNewest 0 "large queue retains the incoming event"
  gate.release
  discard <| waitTask flushing
  appender.close
  expectEq (← delivered.get) (capacity + 1) "large queue exact delivery count"
  expectEq (← markers.get) #[("blocked", 0), ("protected", 1), ("flush", 2), ("last", capacity)]
    "large queue preserves the fence and evicts only the first unfenced event"

private def testBlockingAdmission : IO Unit := do
  let (appender, gate, capture) ← startGated .block
  expectEq (← appender.offer (event "first")) .admitted "first admission"
  gate.waitEntered
  expectEq (← appender.offer (event "second")) .admitted "second admission"
  let producer ← IO.asTask <| appender.offer (event "third")
  waitUntil do
    let stats ← appender.stats
    pure (stats.offered == 3)
  expect (!(← IO.hasFinished producer)) "full blocking admission completed before capacity opened"
  gate.release
  expectEq (← waitTask producer) .admitted "unblocked admission"
  appender.flush
  expectEq (← messages capture) #["first", "second", "third"] "blocking FIFO delivery"
  appender.close

private def testCloseFencesAndWakes : IO Unit := do
  let (appender, gate, _) ← startGated .block
  expectEq (← appender.offer (event "first")) .admitted "first admission"
  gate.waitEntered
  expectEq (← appender.offer (event "second")) .admitted "second admission"
  let producer ← IO.asTask <| appender.offer (event "third")
  waitUntil do
    let stats ← appender.stats
    pure (stats.offered == 3)
  expect (!(← IO.hasFinished producer)) "full producer was not blocked before close"
  let closer ← IO.asTask appender.close .dedicated
  expectEq (← waitTask producer) (.rejected .closing) "close admission fence"
  gate.release
  discard <| waitTask closer
  let stats ← appender.stats
  expectEq stats.phase .closed "closed phase"
  expectEq stats.rejected 1 "close rejection counter"
  expectEq (← appender.offer (event "late")) (.rejected .closed) "closed rejection"

private def testDirectQuiesceFence : IO Unit := do
  let child : StartedAppender := {
    name := "direct-quiesce"
    append := fun _ => pure ()
  }
  let appender ← AsyncAppender.start child
    (options := { capacity := 1, overflowPolicy := .block })
  appender.quiesce
  expectEq (← appender.offer (event "late")) .quiesced "direct quiesce admission"
  let stats ← appender.stats
  expectEq stats.phase .open "direct quiesce phase"
  expect stats.quiescing "direct quiesce state"
  expectEq stats.rejected 1 "direct quiesce rejection"
  expectError (appender.append (event "late")) "while quiescing" "direct append after quiesce"
  appender.asStarted.append (event "retained")
  appender.close
  expectEq (← appender.stats).delivered 1 "quiescence still drains retained writes"

private def testCloseAwaitsChildQuiescence : IO Unit := do
  let quiesceGate ← Gate.new
  let childClosed ← IO.Promise.new
  let child : StartedAppender := {
    name := "ordered-quiesce"
    append := fun _ => pure ()
    quiesce := quiesceGate.enter
    close := childClosed.resolve ()
  }
  let appender ← AsyncAppender.start child
  let closing ← IO.asTask appender.close .dedicated
  quiesceGate.waitEntered
  expect (!(← childClosed.isResolved)) "child closed before quiescence completed"
  expect (!(← IO.hasFinished closing)) "async close returned during child quiescence"
  quiesceGate.release
  discard <| waitTask closing
  expect (← childClosed.isResolved) "child did not close after quiescence"

private def testConcurrentQuiescenceIsShared : IO Unit := do
  let quiesceGate ← Gate.new
  let quiesceCalls ← IO.mkRef 0
  let child : StartedAppender := {
    name := "shared-quiesce"
    append := fun _ => pure ()
    quiesce := do
      quiesceCalls.modify (· + 1)
      quiesceGate.enter
  }
  let appender ← AsyncAppender.start child
  let first ← IO.asTask appender.quiesce .dedicated
  quiesceGate.waitEntered
  let second ← IO.asTask appender.quiesce .dedicated
  expect (!(← IO.hasFinished first)) "first quiesce crossed the child gate"
  expect (!(← IO.hasFinished second)) "concurrent quiesce did not share completion"
  expectEq (← quiesceCalls.get) 1 "exact child quiesce before release"
  quiesceGate.release
  discard <| waitTask first
  discard <| waitTask second
  appender.close
  expectEq (← quiesceCalls.get) 1 "cached child quiesce during close"

private def testQuiescenceFailureIsReplayed : IO Unit := do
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
  let appender ← AsyncAppender.start child
  expectError appender.quiesce "quiesce failed" "first quiesce failure"
  expectError appender.quiesce "quiesce failed" "repeated quiesce failure"
  expectError appender.close "quiesce failed" "close after quiesce failure"
  expectError appender.close "quiesce failed" "repeated close after quiesce failure"
  expectEq (← quiesceCalls.get) 1 "cached failed child quiesce"
  expectEq (← closeCalls.get) 1 "child close after quiesce failure"
  let stats ← appender.stats
  expectEq stats.phase .failed "quiesce-failed phase"
  expectEq stats.closeFailures 1 "quiesce-failed close counter"

private def testFlushBarrier : IO Unit := do
  let gate ← Gate.new
  let operations ← Std.Mutex.new (#[] : Array String)
  let record (operation : String) : IO Unit :=
    operations.atomically do modify (·.push operation)
  let child : StartedAppender := {
    name := "barrier"
    append := fun logged => do
      if logged.message == "first" then gate.enter
      record s!"append:{logged.message}"
    flush := record "flush"
    close := record "close"
  }
  let appender ← AsyncAppender.start child (options := { capacity := 2 })
  discard <| appender.offer (event "first")
  gate.waitEntered
  discard <| appender.offer (event "second")
  let flushing ← IO.asTask appender.flush
  expect (!(← IO.hasFinished flushing)) "flush crossed an earlier blocked append"
  gate.release
  discard <| waitTask flushing
  let beforeClose ← operations.atomically get
  expectEq beforeClose #["append:first", "append:second", "flush"]
    "worker-ordered flush"
  appender.close

private def testFlushFailureIsolation : IO Unit := do
  let flushCalls ← IO.mkRef 0
  let diagnosticCalls ← IO.mkRef 0
  let services : RuntimeServices := {
    diagnostic := fun _ => diagnosticCalls.modify (· + 1)
  }
  let child : StartedAppender := {
    name := "flush-failure"
    append := fun _ => pure ()
    flush := do
      let count ← flushCalls.get
      flushCalls.set (count + 1)
      if count == 0 then throw (IO.userError "first flush failed")
  }
  let appender ← AsyncAppender.start child services
  discard <| appender.offer (event "before")
  expectError appender.flush "first flush failed" "flush barrier failure"
  discard <| appender.offer (event "after")
  appender.flush
  let stats ← appender.stats
  expectEq stats.delivered 2 "delivery after flush failure"
  expectEq stats.flushFailures 1 "flush failure counter"
  expectEq (← diagnosticCalls.get) 0 "explicit flush failure diagnostics"
  appender.close

private def testChildFailureIsolation : IO Unit := do
  let capture ← Capture.new
  let diagnosticCalls ← IO.mkRef 0
  let services : RuntimeServices := {
    diagnostic := fun diagnostic => do
      diagnosticCalls.modify (· + 1)
      throw <| IO.userError s!"diagnostic rejected: {diagnostic.message}"
  }
  let child : StartedAppender := {
    name := "child-failure"
    append := fun logged =>
      if logged.message == "bad" then
        throw (IO.userError "child rejected event")
      else
        capture.append logged
  }
  let appender ← AsyncAppender.start child services
  discard <| appender.offer (event "bad")
  discard <| appender.offer (event "good")
  appender.flush
  expectEq (← messages capture) #["good"] "delivery after child failure"
  let stats ← appender.stats
  expectEq stats.appendFailures 1 "child failure counter"
  expectEq stats.delivered 1 "successful delivery counter"
  expectEq (← diagnosticCalls.get) 1 "nonrecursive diagnostic count"
  appender.close

private def cachedFlushEof (owner : RuntimeServices) (suppressed : Bool) : IO StartedAppender := do
  let spec := AppenderSpec.custom "cached" fun _ => pure {
    append := fun _ => pure ()
    flush := throw IO.Error.unexpectedEof
  }
  let cached ← spec.start owner
  let close := if suppressed then owner.withDiagnosticsSuppressed cached.close else cached.close
  let .error .unexpectedEof ← close.toBaseIO | fail "expected a serialized flush EOF"
  return cached

private def expectNoLinks (label : String) : IO Unit := do
  expectEq (← Internal.diagnosticLinkCount) 0 label
  expect (← Internal.diagnosticViewsEmpty) s!"{label} (active submitting view)"

private def forwardStarted (child : StartedAppender) : StartedAppender := {
  name := child.name
  append := child.append
  flush := child.flush
  quiesce := child.quiesce
  close := child.close
}

private def testDiagnosticLinkRetirement : IO Unit := do
  let services : RuntimeServices := {}
  let start (async : Bool) (owner : RuntimeServices) (child : StartedAppender) :
      IO (StartedAppender × IO Unit × IO Unit) := do
    if async then
      let worker ← AsyncAppender.start child owner
      return (worker.asStarted, worker.flush, worker.close)
    let suppressor ← DuplicateSuppressor.start child owner
    return (suppressor.asStarted, suppressor.flush, suppressor.close)
  let target : AppenderTarget := { append := fun _ => pure () }
  for async in [false, true] do
    for _ in [:8] do
      let owner ← services.activate
      let child ← StartedAppender.serialized "fresh" target
      let (_, _, close) ← start async owner child
      expectEq (← Internal.diagnosticLinkCount) 2 "fresh owner and serialized child are linked"
      close
      expectNoLinks "fresh composition retained a link"

  let owner ← services.activate
  let mut retained : Array (IO Unit) := #[]
  for i in [:8] do
    let child ← StartedAppender.serialized "retained" { target with flush := throw IO.Error.unexpectedEof }
    let inner ← services.activateFor child
    let (started, flush, close) ← start (i % 2 == 0) owner child
    owner.withDiagnosticsSuppressed do
      expect (← inner.diagnosticsSuppressed) "live child lost its owner"
      let .error .unexpectedEof ← close.toBaseIO | fail "missing initial suppressed EOF"
    expectNoLinks "failed close retained a link on a reused owner"
    let wrapped := (started.withFilter (.constant .deny)).withDiagnosticGuards owner
    let check := do
      inner.withDiagnosticsSuppressed do
        expect (!(← owner.diagnosticsSuppressed)) "retired child still suppresses its former owner"
      for action in [flush, close, started.flush, started.close, wrapped.flush, wrapped.close,
                     wrapped.closeAfter #[event "late"]] do
        for observer in [owner, inner] do
          let some (.unexpectedEof, true) ← observer.attemptObserved #[] action
            | fail "retained handle lost the cached EOF or its suppression"
          expectNoLinks "post-close replay retained a link"
    check
    retained := retained.push check
  for check in retained do check

private def testSpecLinkRetirement : IO Unit := do
  let services : RuntimeServices := {}
  let owner ← services.activate
  let inner ← services.activate
  let closes ← IO.mkRef 0
  let acquired ← StartedAppender.serialized "partial" {
    append := fun _ => pure ()
    close := closes.modify (· + 1)
  }
  let broken : IO Unit := Internal.startDecorator owner acquired fun _ _ => fail "construction failed"
  expectError broken "construction failed" "startup unwind after link acquisition"
  expectEq (← closes.get) 1 "startup unwind retired the child"
  expectNoLinks "startup unwind retained a lifecycle link"

  let base := AppenderSpec.custom "linked" fun _ => pure { append := fun _ => pure () }
  let spec := (base.mapStarted fun _ child => pure (child.withDiagnosticGuards inner))
    |>.withFilter (.constant .accept)
  for decorated in [spec, spec.async, spec.suppressDuplicates] do
    let started ← decorated.start owner
    inner.withDiagnosticsSuppressed do
      expect (← owner.diagnosticsSuppressed) "started spec lost its lifecycle link"
    started.closeAfter #[event "final"]
    expectNoLinks "terminal spec close retained a link"
    started.close
    expectNoLinks "repeated spec close retained a link"
    let broken := decorated.mapStarted fun _ _ => fail "startup failed"
    expectError (discard <| broken.start owner) "startup failed" "failed decorator acquisition"
    expectNoLinks "decorator rollback retained a link"
    let failed := AppenderSpec.custom "failed" fun _ => fail "startup failed"
    let config : Loggers.LogConfig := { services := owner, appenders := #[decorated, failed] }
    expectError (discard config.start) "startup failed" "failed runtime acquisition"
    expectNoLinks "runtime rollback retained a link"

  for decorated in [spec.suppressDuplicates, spec.async] do
    let started ← decorated.start owner
    try
      let failing := started.withTerminalBatch fun _ => throw IO.Error.unexpectedEof
      let .error .unexpectedEof ← (failing.tryCloseAfter #[]).toBaseIO
        | fail "lost replacement terminal hook failure"
      expectNoLinks "replacement terminal hook bypassed decorator retirement"
    finally
      started.close

  -- The original worker does not own the link introduced by the later mapping.
  let saved ← IO.mkRef (none : Option StartedAppender)
  let mapped := base.async.mapStarted fun _ child => do
    saved.set (some child)
    pure (child.withDiagnosticGuards inner)
  let started ← mapped.start owner
  let some original ← saved.swap none | fail "missing original async appender"
  let wrapped := started.withTerminalBatch original.closeAfter
  inner.withDiagnosticsSuppressed do
    expect (← owner.diagnosticsSuppressed) "mapped worker lost its lifecycle link"
  wrapped.closeAfter #[event "final"]
  expectNoLinks "late terminal hook retained the spec's lifecycle link"

  -- A failing replacement must retire both the nested spec and its outer owner.
  let layered := base.mapStarted fun _ child => do
    child.close
    mapped.start owner
  let started ← layered.start (← services.activate)
  let some original ← saved.swap none | fail "missing nested async appender"
  let failing := started.withTerminalBatch fun events => do
    original.closeAfter events
    throw IO.Error.unexpectedEof
  let filtered := (failing.withFilter (.constant .deny)).withDiagnosticGuards inner
  let .error .unexpectedEof ← (filtered.tryCloseAfter #[event "final"]).toBaseIO
    | fail "lost late terminal hook failure"
  expectNoLinks "failed terminal hook retained a layered spec link"

  -- A fresh record has none of the nested acquisition's private fields.
  -- Bypass even its forwarding close, leaving only the inherited retirement action.
  let forward (spec : AppenderSpec) := spec.mapStarted fun _ child => pure (forwardStarted child)
  let started ← (forward layered).start owner
  let some original ← saved.swap none | fail "missing forwarded async appender"
  (started.withTerminalBatch original.closeAfter).closeAfter #[event "forwarded"]
  expectNoLinks "fresh forwarding record lost retirement at a late terminal hook"

  let sequential ← spec.start owner
  expect (!(← sequential.tryCloseAfter #[])) "sequential spec acquired a terminal hook"
  inner.withDiagnosticsSuppressed do
    expect (← owner.diagnosticsSuppressed) "probing a sequential spec retired its link"
  let replaced := { sequential with close := throw IO.Error.unexpectedEof }
  let .error .unexpectedEof ← (replaced.closeAfter #[]).toBaseIO
    | fail "lost replacement close failure"
  expectNoLinks "replaced sequential close retained the spec's lifecycle link"
  sequential.close

  let mappedSequential := base.mapStarted fun _ child => do
    saved.set (some child)
    pure (child.withDiagnosticGuards inner)
  let layeredSequential := base.mapStarted fun _ child => do
    child.close
    mappedSequential.start owner
  for async in [false, true] do
    let started ← (forward layeredSequential).start owner
    let some original ← saved.swap none | fail "missing forwarded sequential appender"
    let replaced := { started with close := original.close }
    if async then
      (← AsyncAppender.start replaced owner).close
    else
      (← DuplicateSuppressor.start replaced owner).close
    expectNoLinks s!"fresh forwarding record lost retirement at a replaced close (async={async})"

  let replaceClose : IO StartedAppender := do
    let started ← mappedSequential.start owner
    let some original ← saved.swap none | fail "missing original sequential appender"
    let replaced := { started with close := original.close }
    expectEq (← Internal.diagnosticLinkCount) 2 "sequential spec acquired its link"
    return replaced
  for async in [false, true] do
    for (batch, failClose) in [(#[event "final"], false), (#[], false), (#[event "final"], true)] do
      let replaced ← replaceClose
      let replaced := if failClose then
          { replaced with close := replaced.close *> throw IO.Error.unexpectedEof }
        else replaced
      let shutdown := do
        if async then
          let worker ← AsyncAppender.start replaced owner
          worker.closeAfter batch
        else
          let suppressor ← DuplicateSuppressor.start replaced owner
          suppressor.closeAfter batch
      if failClose then
        let .error .unexpectedEof ← shutdown.toBaseIO | fail "lost replacement close error"
      else shutdown
      expectNoLinks s!"decorator retained a replaced child's link (async={async}, size={batch.size})"
      expectError (replaced.append (event "late")) "closed" "replacement retired the original"

  let replaced ← replaceClose
  let rollback : IO Unit := Internal.startDecorator owner replaced fun _ _ => fail "construction failed"
  expectError rollback "construction failed" "rollback with a replaced child close"
  expectNoLinks "startup rollback retained a replaced child's link"

  let closing := spec.mapStarted fun _ child => pure { child with close := do
    child.close
    throw IO.Error.unexpectedEof }
  let runtime ← ({ services := owner, appenders := #[closing] } : Loggers.LogConfig).start
  let .error .unexpectedEof ← (inner.withDiagnosticsSuppressed runtime.close).toBaseIO
    | fail "missing runtime close EOF"
  expectNoLinks "failed runtime close retained a link"
  for action in [runtime.flush, runtime.close, runtime.core.close] do
    let some (.unexpectedEof, true) ← inner.attemptObserved #[] action
      | fail "retired runtime lost the child's cached suppression"
    expectNoLinks "runtime replay retained a link"

  let child ← StartedAppender.serialized "worker" { append := fun _ => pure () }
  let worker ← AsyncAppender.start child owner
  expect (← worker.requestFailure (IO.userError "fault")) "supervised failure was rejected"
  expectError worker.flush "fault" "retirement without a close caller"
  expectNoLinks "failed worker retained a link after retiring its child"
  expectError worker.close "fault" "join failed worker"
  expectNoLinks "supervised failure replay retained a link"

private def testSuppressedAppendReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let cached ← cachedFlushEof owner true
  let attempts ← IO.mkRef 0
  let child : StartedAppender := {
    name := "forwarding"
    append := fun logged => do
      if logged.message == "replay" then
        attempts.modify (· + 1)
        cached.flush
  }
  let capture ← Capture.new
  let next : StartedAppender := { name := "next", append := capture.append }
  let failure? ← owner.attemptObserved #[] do
    routeEvent owner #[child, next] (event "replay")
    -- The discarded append must not suppress a later error in the enclosing observer.
    throw IO.Error.unexpectedEof
  expectEq (← attempts.get) 1 "routed append attempted the cached flush"
  expectEq (← messages capture) #["replay"] "routing continued after a suppressed failure"
  expectEq (← reports.get) #[] "suppressed routed append replay"
  let some (.unexpectedEof, false) := failure? | fail "append replay leaked into the enclosing observer"

  let worker ← AsyncAppender.start child owner
  expectEq (← worker.offer (event "replay")) .admitted "async replay admitted"
  expectEq (← worker.offer (event "good")) .admitted "subsequent delivery admitted"
  worker.close
  let stats ← worker.stats
  expectEq (← attempts.get) 2 "async append attempted the cached flush"
  expectEq stats.appendFailures 1 "suppressed async failure counted"
  expectEq stats.delivered 1 "delivery continued after a suppressed async failure"
  expectEq (← reports.get) #[] "suppressed async append replay"

private def testAsyncDiagnosticGuard : IO Unit := do
  let options : AsyncOptions := { capacity := 1, overflowPolicy := .dropNewest }
  for nested in [false, true] do
    let calls ← IO.mkRef 0
    let attempted ← IO.mkRef (#[] : Array String)
    let queued ← IO.Promise.new
    let runtimeRef ← IO.mkRef (none : Option StartedRuntime)
    let failing := AppenderSpec.custom "recursive-async" fun _ => pure {
      append := fun logged => do
        attempted.modify (·.push logged.message)
        throw (IO.userError "async sink failed")
    }
    let child := failing.async options
    let config : Loggers.LogConfig := {
      appenders := #[if nested then child.async options else child]
      services := {
        diagnostic := fun _ => do
          calls.modify (· + 1)
          -- Limit the probe to one nested offer even on a broken implementation.
          if (← calls.get) == 1 then
            if let some runtime ← runtimeRef.get then
              runtime.core.sink (event "diagnostic")
              queued.resolve ()
      }
    }
    let runtime ← config.start
    runtimeRef.set (some runtime)
    runtime.core.sink (event "original")
    let some () ← IO.wait queued.result? | fail "diagnostic admission promise dropped"
    -- The failing worker cannot process the nested event until its hook returns.
    runtime.flush
    expectEq (← attempted.get) #["original", "diagnostic"] "diagnostic really reached the sink"
    expectEq (← calls.get) 1 "deferred diagnostic failure did not feed back"
    runtime.core.sink (event "independent")
    runtime.flush
    expectEq (← calls.get) 2 "diagnostic guard released for later failures"
    runtime.close
    runtimeRef.set none

private def testDirectDiagnosticGuard : IO Unit := do
  for sameServices in [true, false] do
    let calls ← IO.mkRef 0
    let attempted ← IO.mkRef (#[] : Array String)
    let outer ← IO.mkRef (none : Option AsyncAppender)
    let sink : StartedAppender := {
      name := "direct-failure"
      append := fun logged => do
        attempted.modify (·.push logged.logger)
        throw (IO.userError "direct sink failed")
    }
    let services : RuntimeServices := {
      diagnostic := fun _ => do
        calls.modify (· + 1)
        -- Cap feedback even if suppression is broken. Switch keys to force eviction.
        if (← calls.get) == 1 then
          if let some appender ← outer.get then
            discard <| appender.offer { event "diagnostic" with logger := "B" }
    }
    let child ← DuplicateSuppressor.start sink services { capacity := 1 }
    let appender ← AsyncAppender.start child.asStarted (if sameServices then services else {})
      { capacity := 1, overflowPolicy := .dropNewest }
    outer.set (some appender)
    try
      expectEq (← appender.offer { event "original" with logger := "A" }) .admitted
        "direct original admission"
      -- The first barrier waits for the hook. Its offer may have queued behind that
      -- barrier, so a second one waits for the nested delivery while still open.
      appender.flush
      appender.flush
      expectEq (← attempted.get) #["A", "B"] "direct diagnostic sink attempts"
      expectEq (← child.stats).evictions 1 "diagnostic evicts the original key"
      expectEq (← calls.get) 1 "direct diagnostic callback count"
    finally
      outer.set none
      appender.close

private def testCrossThreadDiagnosticGuard : IO Unit := do
  let hook ← Gate.new
  let calls ← IO.mkRef 0
  let attempted ← IO.mkRef (#[] : Array String)
  let sink : StartedAppender := {
    name := "cross-thread-failure"
    append := fun logged => do
      attempted.modify (·.push logged.logger)
      throw (IO.userError "cross-thread sink failed")
  }
  let services : RuntimeServices := {
    diagnostic := fun _ => do
      calls.modify (· + 1)
      -- Only the first callback requests a nested offer, even on failure.
      if (← calls.get) == 1 then hook.enter
  }
  let child ← DuplicateSuppressor.start sink services { capacity := 1 }
  let appender ← AsyncAppender.start child.asStarted services
    { capacity := 1, overflowPolicy := .dropNewest }
  try
    -- Keep the worker in A's callback until a different thread has offered B.
    let offerNested : IO Admission := do
      hook.waitEntered
      try
        appender.offer { event "diagnostic" with logger := "B" }
      finally
        hook.release
    let nested ← IO.asTask offerNested .dedicated
    expectEq (← appender.offer { event "original" with logger := "A" }) .admitted
      "cross-thread original admission"
    expectEq (← waitTask nested) .admitted "cross-thread diagnostic admission"
    appender.flush
    expectEq (← attempted.get) #["A", "B"] "cross-thread diagnostic sink attempts"
    expectEq (← calls.get) 1 "cross-thread diagnostic callback count"
  finally
    appender.close

private def testPostRouteDiagnosticGuard : IO Unit := do
  let check (wrap : StartedAppender → RuntimeServices → IO StartedAppender) : IO Nat := do
    let firstSink ← Gate.new
    let secondSink ← Gate.new
    let hook ← Gate.new
    let calls ← IO.mkRef 0
    let services : RuntimeServices := {
      diagnostic := fun diagnostic => do
        calls.modify (· + 1)
        if diagnostic.component == "first" then hook.enter
    }
    let inner ← services.activate
    let outer ← services.activate
    let independentCalls ← IO.mkRef 0
    let independent ← ({
      diagnostic := fun _ => independentCalls.modify (· + 1)
    } : RuntimeServices).activate
    let failing (name : String) (gate : Gate) : StartedAppender := {
      name
      append := fun _ => do
        gate.enter
        fail s!"{name} sink failed"
    }
    let child ← AsyncAppender.start (failing "first" firstSink) inner
    let first ← wrap child.asStarted outer
    let second ← AsyncAppender.start (failing "second" secondSink) outer
    try
      routeEvent outer #[first, second.asStarted] (event "A")
      -- Neither sink can fail until both workers have entered and the route has returned.
      firstSink.waitEntered
      secondSink.waitEntered
      firstSink.release
      hook.waitEntered
      secondSink.release
      second.flush
      expectEq (← second.stats).appendFailures 1 "second sink failed during the first hook"
      independent.report { component := "probe", operation := .append, message := "failed" }
      expectEq (← independentCalls.get) 1 "independent tree reports during the first hook"
      calls.get
    finally
      for gate in [firstSink, secondSink, hook] do gate.release
      first.close
      second.close
  let owned ← check fun child outer => return (← DuplicateSuppressor.start child outer).asStarted
  let wrapped ← check fun child outer => pure (child.withDiagnosticGuards outer)
  expectEq (owned, wrapped) (1, 1) "post-route callbacks (suppressor, withDiagnosticGuards)"

private def testReverseDiagnosticGuard (activateOuter : Bool) : IO Unit := do
  let hook ← Gate.new
  let failure ← Gate.new
  let calls ← IO.mkRef 0
  let attempted ← IO.mkRef (#[] : Array (String × Bool))
  let delivered ← IO.mkRef (#[] : Array String)
  let services : RuntimeServices := {
    diagnostic := fun _ => do
      calls.modify (· + 1)
      if (← calls.get) == 1 then hook.enter
  }
  let inner ← services.activate
  let outer ← if activateOuter then services.activate else pure services
  let child ← AsyncAppender.start {
    name := "reverse-failure"
    append := fun logged => do
      delivered.modify (·.push logged.message)
      failure.enter
      throw (IO.userError "B failed at the sink")
  } inner
  let owner ← DuplicateSuppressor.start child.asStarted outer
  let filteredFor (route : RuntimeServices) := owner.asStarted.withFilters #[{
    apply := fun logged => do
      let suppressed ← route.diagnosticsSuppressed
      attempted.modify (·.push (logged.message, suppressed))
      if logged.message == "A" then throw (IO.userError "A failed in the filter")
      pure .accept
  }]
  let filtered := filteredFor outer
  let first ← IO.asTask (routeEvent outer #[filtered] (event "A")) .dedicated
  try
    hook.waitEntered
    expect (← inner.diagnosticsSuppressed) "A's filter diagnostic guards the async child"
    routeEvent outer #[filtered] (event "B")
    hook.release
    waitTask first
    -- Only B's worker still holds suppression when the filter fails again.
    failure.waitEntered
    expect (← inner.diagnosticsSuppressed) "B's worker holds the inner guard"
    if activateOuter then
      expect (← outer.diagnosticsSuppressed) "B's worker also guards the composed outer tree"
    else
      expect (!(← outer.diagnosticsSuppressed)) "A's callback released the fallback guard"
    let reporting := { filtered with
      append := fun logged => do
        try
          filtered.append logged
        catch error =>
          outer.report {
            component := filtered.name
            operation := .append
            message := toString error
          } }
    (reporting.withDiagnosticGuards outer).append (event "A")
    expectEq (← calls.get) 1
      s!"direct decorator observes B's inner guard (activated: {activateOuter})"
    routeEvent outer #[filtered] (event "A")
    expectEq (← calls.get) 1 "B's suppressed delivery guards the outer filter"
    routeEvent outer #[filtered.withDiagnosticGuards outer] (event "A")
    expectEq (← calls.get) 1 "rewrapping the filter preserves B's inner guard"
    expectEq (← outer.diagnosticsSuppressed) activateOuter "only composed guards stay linked"
    let otherOuter ← services.activate
    expect (!(← otherOuter.diagnosticsSuppressed)) "uncomposed guard starts idle"
    routeEvent otherOuter #[filteredFor otherOuter] (event "A")
    expectEq (← calls.get) 1 "B's delivery guards the uncomposed route's filter"
    expect (!(← otherOuter.diagnosticsSuppressed)) "uncomposed guard released after routing"
    failure.release
    owner.flush
    expectEq (← attempted.get)
      #[("A", false), ("B", true), ("A", true), ("A", true), ("A", true), ("A", true)]
      "reverse composition filter attempts and suppression"
    expectEq (← delivered.get) #["B"] "only B reached the async sink"
    expectEq (← child.stats).appendFailures 1 "B failed at the async sink"
    expectEq (← calls.get) 1 "reverse composition diagnostic callback count"
  finally
    hook.release
    failure.release
    owner.close
  expectNoLinks "reverse composition released every link"
  inner.withDiagnosticsSuppressed do
    expect (!(← outer.diagnosticsSuppressed)) "retired reverse composition joined the trees"
  for replay in [owner.close, owner.flush, owner.asStarted.flush, (filtered.withDiagnosticGuards outer).close] do
    replay
    expectNoLinks "reverse composition replay retained links"

private def testSharedRouteDiagnosticGuard : IO Unit := do
  let hook ← Gate.new
  let failure ← Gate.new
  let calls ← IO.mkRef 0
  let attempted ← IO.mkRef (#[] : Array (String × Bool))
  let services : RuntimeServices := {
    diagnostic := fun _ => do
      calls.modify (· + 1)
      if (← calls.get) == 1 then hook.enter
  }
  let inner ← services.activate
  let outer ← services.activate
  let child ← AsyncAppender.start {
    name := "first"
    append := fun _ => do
      failure.enter
      throw (IO.userError "A failed at the async sink")
  } inner
  let first := child.asStarted.withFilters #[
    .pure fun logged => if logged.message == "A" then .accept else .deny
  ]
  let second ← (AppenderSpec.custom "second" fun _ => pure {
    append := fun logged => do
      let suppressed ← outer.diagnosticsSuppressed
      attempted.modify (·.push (logged.message, suppressed))
      if logged.message == "B" then throw (IO.userError "B failed at the second sink")
  }).start outer
  let appenders := #[first, second]
  try
    routeEvent outer appenders (event "A")
    -- Start the callback after the first route has released its guards.
    failure.release
    hook.waitEntered
    expect (← inner.diagnosticsSuppressed) "A's async callback holds the inner guard"
    expect (!(← outer.diagnosticsSuppressed)) "the route's outer guard starts idle"
    routeEvent outer appenders (event "B")
    expectEq (← child.stats).offered 1 "the first appender denied B"
    expectEq (← calls.get) 1 "shared route diagnostic callback count"
    expectEq (← attempted.get) #[("A", false), ("B", true)] "second appender sees route suppression"
    expect (!(← outer.diagnosticsSuppressed)) "the route released the outer guard"
  finally
    failure.release
    hook.release
    child.close
    second.close

private def testMidRouteDiagnosticGuard : IO Unit := do
  let filtering ← IO.Promise.new
  let hook ← Gate.new
  let calls ← IO.mkRef 0
  let services : RuntimeServices := {
    diagnostic := fun _ => do
      calls.modify (· + 1)
      if (← calls.get) == 1 then hook.enter
  }
  let inner ← services.activate
  let outer ← services.activate
  let first ← AsyncAppender.start {
    name := "first"
    append := fun _ => do
      let some () ← IO.wait filtering.result? | fail "filter entry promise dropped"
      throw (IO.userError "first sink failed")
  } inner
  let second ← AsyncAppender.start {
    name := "second"
    append := fun _ => throw (IO.userError "second sink failed")
  } outer
  let filtered := second.asStarted.withFilters #[{
    apply := fun _ => do
      filtering.resolve ()
      hook.waitEntered
      pure .accept
  }]
  try
    -- Both guards are idle until the second filter lets the first worker fail.
    routeEvent outer #[first.asStarted, filtered] (event "A")
    second.flush
    expectEq (← second.stats).appendFailures 1 "second worker failed during the first hook"
    expectEq (← calls.get) 1 "mid-route diagnostic callback count"
    expect (← outer.diagnosticsSuppressed) "the first hook retains its claims after the route"
    hook.release
    first.flush
    let failure : Diagnostic := { component := "probe", operation := .append, message := "failed" }
    inner.withDiagnosticsSuppressed (outer.report failure)
    outer.withDiagnosticsSuppressed (inner.report failure)
    expectEq (← calls.get) 3 "both trees report independently after the route and hook exit"
  finally
    filtering.resolve ()
    hook.release
    first.close
    second.close

private def testBlockedAdmissionDiagnosticGuard : IO Unit := do
  let current ← Gate.new
  let filler ← Gate.new
  let failure ← Gate.new
  let hook ← Gate.new
  let admitted ← Gate.new
  let calls ← IO.mkRef 0
  let services : RuntimeServices := {
    diagnostic := fun diagnostic => do
      calls.modify (· + 1)
      if diagnostic.component == "first" then hook.enter
  }
  let inner ← services.activate
  let outer ← services.activate
  let first ← AsyncAppender.start {
    name := "first"
    append := fun _ => do
      failure.enter
      fail "first sink failed"
  } inner
  let second ← AsyncAppender.start {
    name := "second"
    append := fun logged => match logged.message with
      | "current" => current.enter
      | "filler" => filler.enter
      | _ => fail "second sink failed"
  } outer { capacity := 1, overflowPolicy := .block }
  -- Keep the route linked until the first callback has returned.
  let started := second.asStarted
  let gated := { started with append := fun logged => do
    started.append logged
    admitted.enter }
  try
    expectEq (← second.offer (event "current")) .admitted "current admission"
    current.waitEntered
    expectEq (← second.offer (event "filler")) .admitted "filler admission"
    let route ← IO.asTask (routeEvent outer #[first.asStarted, gated] (event "A")) .dedicated
    failure.waitEntered
    -- The offer counter advances after the initial suppression snapshot.
    waitUntil do pure ((← second.stats).offered == 3)
    expectEq (← second.stats).admitted 2 "A is blocked on the full queue"
    expect (!(← outer.diagnosticsSuppressed)) "A's offer started with idle guards"
    failure.release
    hook.waitEntered
    current.release
    filler.waitEntered
    admitted.waitEntered
    expectEq (← second.stats).admitted 3 "A entered the queue during the callback"
    hook.release
    first.flush
    admitted.release
    waitTask route
    filler.release
    second.flush
    expectEq (← second.stats).appendFailures 1 "A failed after the callback and route ended"
    expectEq (← calls.get) 1 "blocked admission diagnostic callback count"
  finally
    for gate in [current, filler, failure, hook, admitted] do gate.release
    first.close
    second.close

private def testConcurrentLinkedReports : IO Unit := do
  let failure : Diagnostic := { component := "probe", operation := .append, message := "failed" }
  for _ in [:128] do
    let ready ← IO.mkRef 0
    let hook ← Gate.new
    let calls ← IO.mkRef 0
    let independentCalls ← IO.mkRef 0
    let independent ← ({
      diagnostic := fun _ => independentCalls.modify (· + 1)
    } : RuntimeServices).activate
    let services : RuntimeServices := {
      diagnostic := fun _ => do
        let first ← calls.modifyGet fun n => (n == 0, n + 1)
        independent.report failure
        -- Hold only the first callback. Both zero and two callbacks must fail
        -- the assertion below without stranding either participant.
        if first then hook.enter
    }
    let left ← services.activate
    -- Put several peers between the two reporters to exercise multi-guard claims.
    let child : StartedAppender := { name := "right", append := fun _ => pure () }
    let mut peers := child
    for _ in [:64] do
      peers := peers.withDiagnosticGuards (← services.activate)
    let right ← services.activate
    let race (action : IO Unit) : IO Unit := do
      ready.modify (· + 1)
      waitUntil do pure ((← ready.get) == 2)
      try
        action
      finally
        hook.release
    -- Link the idle guards first. Forwarding on the right must never see a
    -- partial claim by the left reporter and suppress both failures.
    left.withForwardedSuppression (peers.withDiagnosticGuards right) do
      let direct ← IO.asTask (race (left.report failure)) .dedicated
      race (right.withForwardedSuppression child (right.report failure))
      waitTask direct
    expectEq (← calls.get) 1 "overlapping reports on idle linked guards"
    expectEq (← independentCalls.get) 1 "independent report during the linked callback"

private def testTerminalDiagnosticGuard (activateOuter : Bool) : IO Unit := do
  for useTry in [false, true] do
    let hook ← Gate.new
    let calls ← IO.mkRef 0
    let services : RuntimeServices := {
      diagnostic := fun _ => do
        let first ← calls.modifyGet fun n => (n == 0, n + 1)
        if first then hook.enter
    }
    let inner ← services.activate
    let outer ← if activateOuter then services.activate else pure services
    let child ← DuplicateSuppressor.start {
      name := "terminal-failure"
      append := fun _ => fail "terminal sink failed"
    } inner
    let wrapped := child.asStarted.withDiagnosticGuards outer
    let reporting ← IO.asTask (outer.report {
      component := "outer", operation := .close, message := "failed"
    }) .dedicated
    try
      hook.waitEntered
      -- No route, append or owner lookup has established the wrapper's guards.
      if useTry then
        expect (← wrapped.tryCloseAfter #[event "terminal"]) "lost atomic close hook"
      else
        wrapped.closeAfter #[event "terminal"]
      expectEq (← child.stats).childFailures 1 "terminal append failed at the sink"
      expectEq (← calls.get) 1
        s!"terminal callbacks (activated: {activateOuter}, tryCloseAfter: {useTry})"
      expect (!(← inner.diagnosticsSuppressed)) "retired atomic close retained its wrapper link"
      expectNoLinks "atomic close leaked links"
    finally
      hook.release
      waitTask reporting
      child.close

private def testNestedDiagnosticGuards (activateInner activateOuter : Bool) : IO Unit := do
  let check (action : StartedAppender → IO Unit) (expected : Array String)
      (guardsFirst? : Option Bool := none) : IO Unit := do
    let calls ← IO.mkRef 0
    let services : RuntimeServices := { diagnostic := fun _ => calls.modify (· + 1) }
    let inner ← if activateInner then services.activate else pure services
    let outer ← if activateOuter then services.activate else pure services
    let attempts ← IO.mkRef (#[] : Array String)
    let record (operation : DiagnosticOperation) (message : String) : IO Unit := do
      attempts.modify (·.push message)
      inner.report { component := "nested", operation, message }
    let sink : StartedAppender := {
      name := "nested"
      append := fun logged => record .append logged.message
      flush := record .flush "flush"
      quiesce := record .close "quiesce"
      close := record .close "close"
    }
    -- The filter installs a distinct terminal append that must bypass ordinary admission.
    let filtered := (sink.withDiagnosticGuards inner).withFilters #[
      .pure fun logged => if logged.message == "ordinary" then .accept else .deny
    ]
    let batch := fun (_ : Array LogEvent) => record .close "batch"
    let wrapped := match guardsFirst? with
      | none => filtered.withDiagnosticGuards outer
      | some false => (filtered.withTerminalBatch batch).withDiagnosticGuards outer
      | some true => (filtered.withDiagnosticGuards outer).withTerminalBatch batch
    outer.withDiagnosticsSuppressed (action wrapped)
    expectEq (← attempts.get) expected "nested appender operations"
    expectEq (← calls.get) 0
      s!"nested diagnostics for {expected} (inner: {activateInner}, outer: {activateOuter})"
  check (fun wrapped => wrapped.append (event "ordinary")) #["ordinary"]
  check (fun wrapped => wrapped.closeAfter #[event "terminal"]) #["terminal", "close"]
  for guardsFirst in [false, true] do
    check (fun wrapped => wrapped.closeAfter #[event "terminal"]) #["batch"] (some guardsFirst)
    check (fun wrapped => do
      expect (← wrapped.tryCloseAfter #[event "terminal"]) "lost atomic close hook")
      #["batch"] (some guardsFirst)
  check (fun wrapped => do
    expect (!(← wrapped.tryCloseAfter #[event "probe"])) "unexpected atomic close hook"
    wrapped.appendTerminal (event "terminal")
    wrapped.close) #["terminal", "close"]
  check StartedAppender.flush #["flush"]
  check StartedAppender.quiesce #["quiesce"]
  check StartedAppender.close #["close"]

private def testDirectGuardedCallbacks : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let inner : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.message) }
  let outer ← inner.activate
  let attempts ← IO.mkRef (#[] : Array String)
  let record (operation : DiagnosticOperation) (message : String) := do
    attempts.modify (·.push message)
    inner.report { component := "direct", operation, message }
  let sink : StartedAppender := { name := "direct", append := fun e => record .append e.message }
  let wrapped := (sink.withDiagnosticGuards inner).withDiagnosticGuards outer
  let filtered := wrapped.withFilters #[{ apply := fun _ => do
    record .append "filter"
    pure .deny }]
  outer.withDiagnosticsSuppressed (filtered.append (event "probe"))
  let replaced := { wrapped with close := record .close "replacement" }
  outer.withDiagnosticsSuppressed (replaced.closeAfter #[])
  expectEq (← attempts.get) #["filter", "replacement"] "denying filter and empty sequential close"
  expectEq (← reports.get) #[] "direct callback diagnostics"

private def testChildSuppressionSnapshot : IO Unit := do
  let services : RuntimeServices := {}
  let left ← services.activate
  let bridge ← services.activate
  let sink : StartedAppender := { name := "first", append := fun _ => pure () }
  let first := sink.withDiagnosticGuards left
  left.withDiagnosticsSuppressed do
    expect (← bridge.diagnosticsSuppressedFor first) "snapshot observes the activated child"
    expect (!(← bridge.diagnosticsSuppressed)) "snapshot linked the bridge to the child"
  bridge.withDiagnosticsSuppressed do
    expect (!(← left.diagnosticsSuppressed)) "snapshot linked the child to the bridge"

private def testLayeredSuppressionSnapshot : IO Unit := do
  let services : RuntimeServices := {}
  let left ← services.activate
  let bridge ← services.activate
  let right ← services.activate
  let sink : StartedAppender := {
    name := "first"
    append := fun _ => pure ()
    flush := do expect (← right.diagnosticsSuppressed) "view did not link its guards during flush"
  }
  let first := sink.withDiagnosticGuards left
  let layered := first.withDiagnosticGuards right
  left.withDiagnosticsSuppressed do
    expect (!(← right.diagnosticsSuppressed)) "initial isolation"
    discard <| bridge.diagnosticsSuppressedFor layered
    expect (!(← right.diagnosticsSuppressed)) "snapshot mutated links"
    expect (← bridge.diagnosticsSuppressedFor layered) "snapshot missed the inner guard"
    layered.flush
    expect (!(← right.diagnosticsSuppressed)) "flush retained its view's temporary link"
    expect (!(← bridge.diagnosticsSuppressed)) "snapshot linked the bridge"

private def testIndependentTreeIsolation : IO Unit := do
  let calls ← IO.mkRef 0
  let services : RuntimeServices := { diagnostic := fun _ => calls.modify (· + 1) }
  let spec := AppenderSpec.custom "independent" fun _ => pure { append := fun _ => pure () }
  let first ← spec.start services
  let second ← spec.start services
  let left ← services.activateFor first
  let right ← services.activateFor second
  let bridge ← services.activate
  let failure : Diagnostic := { component := "probe", operation := .append, message := "failed" }
  try
    services.withDiagnosticsSuppressed do
      left.withDiagnosticsSuppressed (right.report failure)
      right.withDiagnosticsSuppressed (left.report failure)
    expectEq (← calls.get) 2 "started trees share neither the fallback nor each other's guard"
    bridge.withForwardedSuppression first do
      -- Unwinding a second link between the same peers must leave the first intact.
      expectError (bridge.withForwardedSuppression first (fail "nested failure"))
        "nested failure" "exceptional handoff"
      bridge.withForwardedSuppression second do
        left.withDiagnosticsSuppressed do
          expect (← right.diagnosticsSuppressed) "suppression crosses nested handoffs"
          right.report failure
      expectEq (← calls.get) 2 "a report checks all linked peers"
      left.withDiagnosticsSuppressed (right.report failure)
      expectEq (← calls.get) 3 "the second tree is independent after its handoff"
    left.withDiagnosticsSuppressed (bridge.report failure)
    expectEq (← calls.get) 4 "normal and exceptional handoffs release their links"

    let left ← services.activateFor (first.withDiagnosticGuards {})
    let right ← services.activateFor (second.withDiagnosticGuards {})
    let failing := first.withFilters #[{ apply := fun _ => fail "filter failed" }]
    services.withDiagnosticsSuppressed do
      expect (← left.diagnosticsSuppressedFor first) "delivery sees the inherited fallback"
      expect (← bridge.diagnosticsSuppressedFor (second.withDiagnosticGuards {}))
        "delivery sees the child's scoped fallback"
      expect (!(← bridge.diagnosticsSuppressedFor second)) "snapshot left no fallback link"
      routeEvent left #[failing.withDiagnosticGuards services] (event "A")
      expectEq (← calls.get) 4 "the route keeps fallback suppression through error reporting"
      expect (!(← left.diagnosticsSuppressed)) "the failed route released the fallback link"
    routeEvent left #[failing.withDiagnosticGuards services] (event "B")
    expectEq (← calls.get) 5 "a later filter failure reports normally"
    left.withDiagnosticsSuppressed (right.report failure)
    right.withDiagnosticsSuppressed (left.report failure)
    expectEq (← calls.get) 7 "independent owners never inherit the fallback guard"

    let bare : StartedAppender := { name := "bare", append := fun _ => pure () }
    let owner ← services.activateFor (bare.withDiagnosticGuards {})
    services.withDiagnosticsSuppressed (owner.report failure)
    expectEq (← calls.get) 8 "an owner without activated children gets a fresh guard"
  finally
    first.close
    second.close

private def testAsyncFallbackGuard : IO Unit := do
  for atAdmission in [true, false] do
    let calls ← IO.mkRef 0
    let inner : RuntimeServices := { diagnostic := fun _ => calls.modify (· + 1) }
    let outer ← inner.activate
    let busy ← Gate.new
    let sink : StartedAppender := {
      name := "fallback"
      append := fun logged => do
        if logged.message == "block" then
          busy.enter
        else
          inner.report { component := "fallback", operation := .append, message := logged.message }
      -- The started close hook must already be guarded before the worker takes the batch.
      quiesce := inner.report { component := "fallback", operation := .close, message := "quiesce" }
    }
    let worker ← AsyncAppender.start (sink.withDiagnosticGuards inner) outer
    try
      expectEq (← worker.offer (event "block")) .admitted "blocking event admission"
      busy.waitEntered
      let offer := worker.offer (event "suppressed")
      let deliver := do
        busy.release
        worker.flush
      -- Separate suppression captured by the queue from suppression first seen by the worker.
      if atAdmission then
        expectEq (← outer.withDiagnosticsSuppressed offer) .admitted "suppressed admission"
        deliver
      else
        expectEq (← offer) .admitted "idle admission"
        outer.withDiagnosticsSuppressed deliver
      expectEq (← worker.stats).delivered 2 "fallback child received both events"
      expectEq (← calls.get) 0 s!"fallback delivery diagnostics (at admission: {atAdmission})"
      expectEq (← worker.offer (event "later")) .admitted "later event admission"
      worker.flush
      expectEq (← calls.get) 1 "fallback guard released after delivery"
      let failing := worker.asStarted.withFilters #[{ apply := fun _ => fail "filter failed" }]
      inner.withDiagnosticsSuppressed do
        routeEvent outer #[failing] (event "probe")
      expectEq (← calls.get) 1 "decorated route retains fallback"
      outer.withDiagnosticsSuppressed do
        worker.asStarted.closeAfter #[event "terminal"]
      expectEq (← worker.stats).terminalDelivered 1 "fallback child received the terminal event"
      expectEq (← calls.get) 1 "async terminal batch forwards suppression"
    finally
      busy.release
      worker.close

  let calls ← IO.mkRef 0
  let inner : RuntimeServices := { diagnostic := fun _ => calls.modify (· + 1) }
  let outer ← inner.activate
  let attempts ← IO.mkRef (#[] : Array String)
  let record (operation : DiagnosticOperation) (message : String) : IO Unit := do
    attempts.modify (·.push message)
    inner.report { component := "fallback", operation, message }

  -- Only the services carry the fallback. The worker receives a bare sink.
  let busy ← Gate.new
  let sink : StartedAppender := {
    name := "inherited"
    append := fun logged =>
      if logged.message == "block" then busy.enter else record .append logged.message
    quiesce := record .close "quiesce"
  }
  let inherited ← outer.activateFor (sink.withDiagnosticGuards inner)
  let worker ← AsyncAppender.start sink inherited
  try
    expectEq (← worker.offer (event "block")) .admitted "inherited blocker admission"
    busy.waitEntered
    expectEq (← worker.offer (event "queued")) .admitted "unsuppressed admission"
    outer.withDiagnosticsSuppressed do
      busy.release
      worker.flush
      expectEq (← calls.get) 0 "delivery inherits fallback after admission"
      worker.quiesce
      expectEq (← calls.get) 0 "direct quiescence inherits fallback"
    expectEq (← attempts.swap #[]) #["queued", "quiesce"] "inherited fallback operations"
    let failing := sink.withFilters #[{ apply := fun _ => fail "filter failed" }]
    inner.withDiagnosticsSuppressed (routeEvent inherited #[failing] (event "probe"))
    expectEq (← calls.get) 0 "routing inherits fallback through filter failure"
  finally
    busy.release
    worker.close

  inherited.withDiagnosticsSuppressed do
    expect (!(← inner.diagnosticsSuppressed)) "the inherited fallback is scoped to handoffs"

  let sink : StartedAppender := {
    name := "fallback"
    append := fun logged => record .append logged.message
    flush := record .flush "flush"
    close := record .close "close"
  }
  let child := sink.withDiagnosticGuards inner
  let worker ← AsyncAppender.start child outer
  try
    worker.flush
    expectEq (← calls.get) 1 "idle flush reports normally"
    outer.withDiagnosticsSuppressed worker.flush
    expectEq (← calls.get) 1 "direct async flush forwards suppression"
    outer.withDiagnosticsSuppressed worker.close
    expectEq (← calls.get) 1 "direct async close forwards suppression"
    expectEq (← attempts.swap #[]) #["flush", "flush", "close"] "async lifecycle attempts"
  finally
    worker.close

  let suppressor ← DuplicateSuppressor.start child outer
  try
    let failing := suppressor.asStarted.withFilters #[{ apply := fun _ => fail "filter failed" }]
    inner.withDiagnosticsSuppressed do
      routeEvent outer #[failing] (event "probe")
    expectEq (← calls.get) 1 "duplicate suppressor route retains fallback"
    outer.withDiagnosticsSuppressed suppressor.flush
    expectEq (← calls.get) 1 "direct suppressor flush forwards suppression"
    outer.withDiagnosticsSuppressed do
      suppressor.closeAfter #[event "terminal"]
    expectEq (← calls.get) 1 "sequential suppressor close forwards suppression"
    expectEq (← attempts.swap #[]) #["flush", "terminal", "close"] "suppressor lifecycle attempts"
  finally
    suppressor.close

  let atomic := child.withTerminalBatch fun _ => record .close "batch"
  let suppressor ← DuplicateSuppressor.start atomic outer
  outer.withDiagnosticsSuppressed do
    suppressor.closeAfter #[event "terminal"]
  expectEq (← calls.get) 1 "atomic suppressor close forwards suppression"
  expectEq (← attempts.swap #[]) #["batch"] "suppressor used the atomic child close"

  -- Quiescence precedes the suppressor's own guarded handoff to the atomic child.
  let probe := { atomic with quiesce := record .close "quiesce" }
  let suppressor ← DuplicateSuppressor.start probe outer
  outer.withDiagnosticsSuppressed do
    suppressor.asStarted.closeAfter #[event "terminal"]
  expectEq (← calls.get) 1 "started suppressor guards the whole terminal operation"
  expectEq (← attempts.get) #["quiesce", "batch"] "started suppressor lifecycle attempts"

  -- Direct handles cannot rely on the started view to guard quiescence.
  for explicit in [false, true] do
    let check (label : String) (quiesce : IO Unit) (closeAfter : Array LogEvent → IO Unit) := do
      attempts.set #[]
      try
        if explicit then
          outer.withDiagnosticsSuppressed quiesce
          expectEq (← attempts.get) #["quiesce"] s!"direct {label} quiescence"
        else
          outer.withDiagnosticsSuppressed (closeAfter #[event "terminal"])
          expectEq (← attempts.get) #["quiesce", "batch"] s!"direct {label} terminal close"
        expectEq (← calls.get) 1 s!"direct {label} callbacks (explicit quiesce: {explicit})"
      finally
        outer.withDiagnosticsSuppressed (closeAfter #[])
    let worker ← AsyncAppender.start probe outer
    check "async" worker.quiesce worker.closeAfter
    let suppressor ← DuplicateSuppressor.start probe outer
    check "suppressor" suppressor.quiesce suppressor.closeAfter

private def testMappedFallbackGuard : IO Unit := do
  let calls ← IO.mkRef 0
  let inner : RuntimeServices := { diagnostic := fun _ => calls.modify (· + 1) }
  let outer ← inner.activate
  let base := AppenderSpec.custom "mapped" fun _ => pure { append := fun _ => pure () }
  let guarded := base.mapStarted fun _ child => pure (child.withDiagnosticGuards inner)
  let forwarded := guarded.mapStarted fun _ child => pure (forwardStarted child)
  -- The filter fails before the fresh forwarding record can invoke its child.
  let failing ← (forwarded.withFilter { apply := fun _ => fail "filter failed" }).start outer
  try
    inner.withDiagnosticsSuppressed (routeEvent outer #[failing] (event "suppressed"))
    expectEq (← calls.get) 0 "mapStarted preserves inherited fallback suppression"
    routeEvent outer #[failing] (event "later")
    expectEq (← calls.get) 1 "mapped filter reports after suppression ends"
  finally
    failing.close

private def testDirectFallbackAdmission : IO Unit := do
  let calls ← IO.mkRef 0
  let inner : RuntimeServices := { diagnostic := fun _ => calls.modify (· + 1) }
  let outer ← inner.activate
  let sink ← Gate.new
  let child : StartedAppender := {
    name := "fallback"
    append := fun logged => do
      if logged.message == "suppressed" then sink.enter
      fail "sink failed"
  }
  let worker ← AsyncAppender.start (child.withDiagnosticGuards inner) outer
  try
    -- An idle worker has no in-flight child call linking the two guards.
    let admission ← inner.withDiagnosticsSuppressed do
      expect (!(← outer.diagnosticsSuppressed)) "only the fallback guard is active"
      worker.offer (event "suppressed")
    expectEq admission .admitted "direct fallback admission"
    sink.waitEntered
    sink.release
    worker.flush
    expectEq (← worker.stats).appendFailures 1 "sink failed after fallback scope ended"
    expectEq (← calls.get) 0 "direct offer captured fallback suppression"
    expectEq (← worker.offer (event "later")) .admitted "later direct admission"
    worker.flush
    expectEq (← calls.get) 1 "direct offer reports after suppression ends"
  finally
    sink.release
    worker.close

-- Only the submitting view carries the fallback. Delivery starts after
-- both the view's link and the original suppression claim have expired.
private def testSubmittingFallbackView : IO Unit := do
  let calls ← IO.mkRef 0
  let fallback : RuntimeServices := { diagnostic := fun _ => calls.modify (· + 1) }
  let owner ← fallback.activate
  let busy ← Gate.new
  let bare : StartedAppender := {
    name := "bare"
    append := fun logged =>
      if logged.message == "block" then busy.enter
      else fallback.report { component := "bare", operation := .append, message := logged.message }
  }
  let worker ← AsyncAppender.start bare owner
  try
    expectEq (← worker.offer (event "block")) .admitted "bare blocker admission"
    busy.waitEntered
    let viewed := worker.asStarted.withDiagnosticGuards fallback
    fallback.withDiagnosticsSuppressed do
      viewed.append (event "queued")
      expect (!(← owner.diagnosticsSuppressed)) "submission kept the fallback linked to the worker"
    expect (!(← fallback.diagnosticsSuppressed)) "submission retained the fallback claim"
    busy.release
    worker.flush
    expectEq (← worker.stats).delivered 2 "bare child received both queued events"
    expectEq (← calls.get) 0 "queued delivery lost the submitting view's fallback"
    worker.asStarted.append (event "later")
    worker.flush
    expectEq (← calls.get) 1 "a later bare delivery inherited the expired view"
  finally
    busy.release
    worker.close

private def testQueuedLifecycleGuards : IO Unit := do
  for (atAdmission, inHook) in [(true, false), (false, false), (true, true)] do
    let calls ← IO.mkRef (#[] : Array DiagnosticOperation)
    let inner : RuntimeServices := { diagnostic := fun d => calls.modify (·.push d.operation) }
    let outer ← inner.activate
    let busy ← Gate.new
    let report (operation : DiagnosticOperation) : IO Unit :=
      inner.report { component := "fallback", operation, message := "probe" }
    let sink : StartedAppender := {
      name := "fallback"
      append := fun logged => if logged.message == "block" then busy.enter else report .append
      flush := report .flush
      close := report .close
    }
    let worker ← AsyncAppender.start (sink.withDiagnosticGuards inner) outer
    try
      expectEq (← worker.offer (event "block")) .admitted "lifecycle blocker admission"
      busy.waitEntered
      -- Use the direct handle so no started-view guard spans the wait.
      let enqueue := do
        let flushing ← IO.asTask worker.flush .dedicated
        waitUntil do pure ((← worker.stats).pendingFlushes == 1)
        let closing ← IO.asTask (worker.closeAfter #[event "terminal"]) .dedicated
        waitUntil do pure ((← worker.stats).queuedTerminal == 1)
        pure (flushing, closing)
      let (flushing, closing) ←
        if inHook then do
          let hook ← Gate.new
          let reporting := { outer with diagnostic := fun _ => hook.enter }
          let task ← IO.asTask (reporting.report {
            component := "hook", operation := .append, message := "original"
          }) .dedicated
          hook.waitEntered
          try
            expectEq (← worker.offer (event "recursive")) .admitted "offer during a hook"
            enqueue
          finally
            hook.release
            waitTask task
        else if atAdmission then outer.withDiagnosticsSuppressed enqueue else enqueue
      let deliver := do
        busy.release
        waitTask flushing
        waitTask closing
      if atAdmission then deliver else outer.withDiagnosticsSuppressed deliver
      if inHook then expectEq (← worker.stats).delivered 2 "recursive offer delivered"
      expectEq (← worker.stats).terminalDelivered 1 "queued terminal delivery"
      -- Only the recursive offer and terminal record retain a returned hook.
      -- Explicit suppression also covers the flush and retirement callbacks.
      expectEq (← calls.swap #[]) (if inHook then #[.flush, .close] else #[])
        s!"queued lifecycle diagnostics (at admission: {atAdmission}, hook: {inHook})"
      report .close
      expectEq (← calls.get) #[.close] "queued lifecycle suppression released"
    finally
      busy.release
      worker.close

private def testForwardedDiagnosticGuards : IO Unit := do
  let calls ← IO.mkRef (#[] : Array String)
  let services : RuntimeServices := {
    diagnostic := fun diagnostic => calls.modify (·.push diagnostic.component)
  }
  let outer ← services.activate
  let independent ← services.activate
  let sink ← AsyncAppender.start {
    name := "sink"
    append := fun _ => throw (IO.userError "sink failed")
  } (← services.activate)
  let busy ← Gate.new
  let filtered := sink.asStarted.withFilters #[{
    apply := fun logged => do
      if logged.message == "block" then
        busy.enter
        return .deny
      independent.report { component := logged.message, operation := .append, message := "probe" }
      pure .accept
  }]
  -- A route can own a different guard from every appender it calls.
  outer.withDiagnosticsSuppressed (routeEvent outer #[filtered] (event "route"))
  sink.flush
  expectEq (← calls.swap #[]) #["route"] "only the independent tree reports during routing"

  -- The worker can also acquire an active guard after admission, before forwarding.
  let workerServices ← services.activate
  let middle ← AsyncAppender.start filtered workerServices
  discard <| middle.offer (event "block")
  busy.waitEntered
  discard <| middle.offer (event "queued")
  workerServices.withDiagnosticsSuppressed do
    busy.release
    middle.flush
  expectEq (← calls.swap #[]) #["queued"] "worker forwards newly active suppression"

  -- Bypass routing and the started view to exercise the suppressor's own handoff.
  let owner ← DuplicateSuppressor.start middle.asStarted outer
  try
    outer.withDiagnosticsSuppressed (owner.append (event "direct"))
    owner.flush
    expectEq (← sink.stats).appendFailures 3 "all forwarded events failed"
    expectEq (← calls.swap #[]) #["direct"] "suppression spans both workers"
    owner.append { event "later" with logger := "new-key" }
    owner.flush
    expectEq (← calls.get) #["later", "sink"] "forwarded guards released"
  finally
    owner.close

private def testActivatedDiagnosticGuards : IO Unit := do
  let calls ← IO.mkRef 0
  let services : RuntimeServices := { diagnostic := fun _ => calls.modify (· + 1) }
  let inner ← services.activate
  let outer ← services.activate
  let independent ← services.activate
  let child ← AsyncAppender.start { name := "inner", append := fun _ => pure () } inner
  let owner ← DuplicateSuppressor.start child.asStarted outer
  try
    let composed ← services.activateFor owner.asStarted
    let failure : Diagnostic := { component := "probe", operation := .append, message := "failed" }
    for layer in [inner, outer] do
      layer.withDiagnosticsSuppressed do
        expect (← composed.diagnosticsSuppressed) "composed view sees the active layer"
        composed.report failure
      composed.withDiagnosticsSuppressed (layer.report failure)
    expectEq (← calls.get) 0 "both activated guards suppress in both directions"
    composed.withDiagnosticsSuppressed (independent.report failure)
    expectEq (← calls.get) 1 "independent tree reports on the same thread"
    composed.report failure
    expectEq (← calls.get) 2 "all composed guards released"
    let rewrapped ← services.activateFor (owner.asStarted.withDiagnosticGuards outer)
    rewrapped.report failure
    expectEq (← calls.get) 3 "rewrapping claims the shared outer guard only once"
  finally
    owner.close

private def testConcurrentDiagnosticIsolation : IO Unit := do
  let hook ← Gate.new
  let services ← ({ diagnostic := fun _ => hook.enter } : RuntimeServices).activate
  let calls ← IO.mkRef 0
  let independent ← AsyncAppender.start {
    name := "independent"
    append := fun _ => throw (IO.userError "independent failure")
  } { diagnostic := fun _ => calls.modify (· + 1) }
  let reporting ← IO.asTask (services.report {
    component := "other"
    operation := .append
    message := "other failure"
  }) .dedicated
  hook.waitEntered
  try
    expectEq (← independent.offer (event "independent")) .admitted "independent admission"
    independent.flush
    expectEq (← calls.get) 1 "active hook does not suppress another tree on another thread"
  finally
    hook.release
    waitTask reporting
    independent.close

private def testConcurrentCloseAndExactJoin : IO Unit := do
  let capture ← Capture.new
  let closeGate ← Gate.new
  let flushCalls ← IO.mkRef 0
  let closeCalls ← IO.mkRef 0
  let shutdownCalls ← IO.mkRef 0
  let serialized ← StartedAppender.serialized "close" {
    append := capture.append
    flush := flushCalls.modify (· + 1)
    close := do
      closeCalls.modify (· + 1)
      closeGate.enter
  }
  -- Count calls at the ownership boundary as well as actual sink operations.
  let child := { serialized with close := do
    shutdownCalls.modify (· + 1)
    serialized.close }
  let appender ← AsyncAppender.start child (options := { capacity := 2 })
  discard <| appender.offer (event "first")
  discard <| appender.offer (event "second")
  let closeOne ← IO.asTask appender.close .dedicated
  let closeTwo ← IO.asTask appender.close .dedicated
  closeGate.waitEntered
  expectEq (← flushCalls.get) 1 "shutdown flush precedes child close"
  expect (!(← IO.hasFinished closeOne)) "first close returned before child retirement"
  expect (!(← IO.hasFinished closeTwo)) "concurrent close did not share worker retirement"
  expectEq (← messages capture) #["first", "second"] "close drain"
  closeGate.release
  discard <| waitTask closeOne
  discard <| waitTask closeTwo
  appender.close
  expectEq (← shutdownCalls.get) 1 "exact child shutdown request"
  expectEq (← flushCalls.get) 1 "exact shutdown flush"
  expectEq (← closeCalls.get) 1 "exact child close"
  expectEq (← appender.stats).phase .closed "joined closed phase"

private def testFilteredChildCloseOverride : IO Unit := do
  let check (shutdown : AsyncAppender → IO Unit) (expected : Array String) : IO Unit := do
    let operations ← IO.mkRef (#[] : Array String)
    let child : StartedAppender := {
      name := "filtered"
      append := fun logged => operations.modify (·.push logged.message)
      close := fail "called the original close after it was replaced"
    }
    let filtered := child.withFilters #[.constant .deny]
    let cleanup : IO Unit := operations.modify (·.push "cleanup")
    let appender ← AsyncAppender.start { filtered with close := cleanup }
    shutdown appender
    appender.close
    expectEq (← operations.get) expected "filtered child shutdown"
  check AsyncAppender.close #["cleanup"]
  check (fun appender => appender.closeAfter #[event "terminal"]) #["terminal", "cleanup"]

private def testReplacedWorkerCallbacks : IO Unit := do
  let worker ← AsyncAppender.start { name := "replaced", append := fun _ => pure () }
  let calls ← IO.mkRef (#[] : Array String)
  let replace (name : String) : IO Unit := do
    calls.modify (·.push name)
    fail s!"replacement {name}"
  let outer ← AsyncAppender.start { worker.asStarted with
    flush := replace "flush"
    quiesce := replace "quiesce"
    close := worker.close *> replace "close" }
  try
    expectError outer.flush "replacement flush" "replaced flush"
    expectError outer.quiesce "replacement quiesce" "replaced quiescence"
    -- The worker's atomic hook still owns shutdown, even for an empty batch.
    expectError (outer.closeAfter #[]) "replacement quiesce" "cached quiescence failure"
    expectEq (← calls.get) #["flush", "quiesce"] "atomic shutdown bypasses replacement close"
    expectEq (← worker.stats).phase .closed "atomic shutdown retired the worker"
  finally
    discard <| outer.close.toBaseIO
    worker.close

private def testEmptyTerminalHook : IO Unit := do
  for async in [false, true] do
    let calls ← IO.mkRef (#[] : Array String)
    let child : StartedAppender := {
      name := "empty-terminal"
      append := fun _ => fail "unexpected terminal write"
      close := calls.modify (·.push "close")
    }
    let atomic := child.withTerminalBatch fun batch => do
      expect batch.isEmpty "expected an empty terminal batch"
      calls.modify (·.push "atomic")
      child.close
      throw IO.Error.unexpectedEof
    let close ← if async then do
        let worker ← AsyncAppender.start atomic
        pure (worker.closeAfter #[])
      else do
        let suppressor ← DuplicateSuppressor.start atomic
        pure (suppressor.closeAfter #[])
    for _ in [:2] do
      let .error .unexpectedEof ← close.toBaseIO | fail "empty batch lost the atomic close error"
    expectEq (← calls.get) #["atomic", "close"] "empty batch ran the atomic hook exactly once"

private def testNestedBlockingCloseProgress : IO Unit := do
  let gate ← Gate.new
  let capture ← Capture.new
  let terminal : StartedAppender := {
    name := "nested-terminal"
    append := fun logged => do
      if logged.message == "first" then gate.enter
      capture.append logged
  }
  let inner ← AsyncAppender.start terminal
    (options := { capacity := 1, overflowPolicy := .block })
  let outer ← AsyncAppender.start inner.asStarted
    (options := { capacity := 1, overflowPolicy := .block })
  expectEq (← outer.offer (event "first")) .admitted "nested first admission"
  gate.waitEntered
  expectEq (← outer.offer (event "second")) .admitted "nested second admission"
  waitUntil do
    pure ((← outer.stats).delivered == 2)
  expectEq (← outer.offer (event "third")) .admitted "nested third admission"
  waitUntil do
    pure ((← inner.stats).offered == 3)
  expectEq (← outer.offer (event "fourth")) .admitted "nested fourth admission"

  let closer ← IO.asTask (outer.closeAfter #[event "terminal"]) .dedicated
  waitUntil do
    pure ((← inner.stats).quiescing)
  expect (!(← IO.hasFinished closer)) "nested close crossed the terminal child"
  let outerBeforeRelease ← outer.stats
  expectEq outerBeforeRelease.appendFailures 0 "nested retained delivery failures"
  gate.release
  discard <| waitTask closer

  expectEq (← messages capture) #["first", "second", "third", "fourth", "terminal"]
    "nested close delivery"
  let outerStats ← outer.stats
  let innerStats ← inner.stats
  expectEq outerStats.phase .closed "outer nested close phase"
  expectEq innerStats.phase .closed "inner nested close phase"
  expectEq outerStats.delivered 4 "outer nested normal deliveries"
  expectEq outerStats.terminalAdmitted 1 "outer nested terminal admission"
  expectEq outerStats.terminalDelivered 1 "outer nested terminal delivery"
  expectEq innerStats.delivered 4 "inner nested normal deliveries"
  expectEq innerStats.terminalAdmitted 1 "inner nested terminal admission"
  expectEq innerStats.terminalDelivered 1 "inner nested terminal delivery"

private def testSupervisedWorkerFailure : IO Unit := do
  let gate ← Gate.new
  let closeCalls ← IO.mkRef 0
  let diagnostics ← IO.mkRef ([] : List Diagnostic)
  let child : StartedAppender := {
    name := "worker-failure"
    append := fun logged =>
      if logged.message == "first" then gate.enter else pure ()
    close := closeCalls.modify (· + 1)
  }
  let appender ← AsyncAppender.start child {
    diagnostic := fun diagnostic => diagnostics.modify (· ++ [diagnostic])
  } (options := { capacity := 2, overflowPolicy := .block })
  expectEq (← appender.offer (event "first")) .admitted "failed-worker first admission"
  gate.waitEntered
  expectEq (← appender.offer (event "discarded")) .admitted
    "failed-worker queued admission"
  let flushing ← IO.asTask appender.flush .dedicated
  waitUntil do
    pure ((← appender.stats).pendingFlushes == 1)

  expect (← appender.requestFailure (IO.userError "worker fault"))
    "worker failure request did not own the transition"
  expectEq (← appender.offer (event "late")) (.rejected .closing)
    "worker failure admission fence"
  gate.release
  expectError (discard <| waitTask flushing) "worker fault" "failed-worker flush barrier"
  expectError appender.close "worker fault" "failed-worker close"
  expectError appender.close "worker fault" "failed-worker repeated close"

  let stats ← appender.stats
  expectEq stats.phase .failed "failed-worker phase"
  expectEq stats.queued 0 "failed-worker queue clear"
  expectEq stats.pendingFlushes 0 "failed-worker barrier clear"
  expectEq stats.delivered 1 "failed-worker completed delivery"
  expectEq stats.discardedOnFailure 1 "failed-worker discarded admission"
  expectEq stats.rejected 1 "failed-worker rejection count"
  expectEq (← closeCalls.get) 1 "failed-worker exact child retirement"
  match ← diagnostics.get with
  | [diagnostic] =>
      expectEq diagnostic.operation .append "failed-worker diagnostic operation"
      expect (diagnostic.message.contains "worker fault") "failed-worker diagnostic message"
  | values => fail s!"failed-worker diagnostics: expected one, got {values.length}"

private def testWorkerFailureWaiter : IO Unit := do
  let check (links : Nat) (waiter : RuntimeServices → AsyncAppender → IO Unit) := do
    let hook ← Gate.new
    let reports ← IO.mkRef (#[] : Array (DiagnosticOperation × String))
    let owner ← ({ diagnostic := fun d => do
      reports.modify (·.push (d.operation, d.message))
      if d.operation == .append then hook.enter
    } : RuntimeServices).activate
    let child ← StartedAppender.serialized "retiring" {
      append := fun _ => pure ()
      close := fail "cleanup failed"
    }
    let worker ← AsyncAppender.start child owner
    try
      expect (← worker.requestFailure (IO.userError "fault")) "worker did not accept failure"
      hook.waitEntered
      -- Wait for the close itself, including inside the observer. Each scope
      -- adds two directed edges between the worker and its serialized child.
      let before ← Internal.diagnosticLinkCount
      let closing ← IO.asTask (waiter owner worker) .dedicated
      waitUntil do return (← Internal.diagnosticLinkCount) >= before + 2 * links
      hook.release
      expectError (waitTask closing) "fault" "close joined a failing worker"
      expectEq (← reports.get) #[(.append, "asynchronous worker failed: fault"), (.close, "cleanup failed")]
        "waiting close suppressed cleanup failure"
      expectNoLinks "worker and waiting close retained a link"
    finally
      hook.release
      discard <| worker.close.toBaseIO
  check 1 fun _ worker => worker.close
  check 2 fun _ worker => worker.asStarted.close
  check 2 fun owner worker =>
    owner.withFailureReporting #[worker.asStarted] worker.name .close worker.close
  check 4 fun owner worker =>
    owner.withFailureReporting #[worker.asStarted] worker.name .close
      (owner.closeAfterFor worker.asStarted #[])
  check 1 fun owner worker => do
    let base := AppenderSpec.custom "joining" fun _ => pure { append := fun _ => pure () }
    let spec := base.mapStarted fun _ child => do
      worker.close
      pure child
    discard <| spec.start owner
  -- A queued shutdown can also join a worker whose hook is still running.
  check 6 fun owner worker => do
    let outer ← AsyncAppender.start worker.asStarted owner
    outer.close

private def testNestedWorkerFailureWaiter (flush : Bool) : IO Unit := do
  let hook ← Gate.new
  let busy ← Gate.new
  let cleanup ← Gate.new
  let reports ← IO.mkRef (#[] : Array (DiagnosticOperation × String))
  let owner ← ({ diagnostic := fun d => do
    reports.modify (·.push (d.operation, d.message))
    if d.operation == .append then hook.enter
  } : RuntimeServices).activate
  let child ← StartedAppender.serialized "retiring" {
    append := fun _ => pure ()
    close := cleanup.enter *> fail "cleanup failed"
  }
  let inner ← AsyncAppender.start child owner
  -- Only the inner handle links the owner to the serialized sink. Its extra
  -- pair of edges tells us exactly when the outer worker has joined it.
  let outer ← AsyncAppender.start {
    name := "forwarding"
    append := fun _ => busy.enter
    flush := inner.flush
    close := inner.close
  } owner
  try
    if !flush then
      expectEq (← outer.offer (event "block")) .admitted "defer the outer close"
      busy.waitEntered
    expect (← inner.requestFailure (IO.userError "fault")) "nested failure was rejected"
    hook.waitEntered
    let before ← Internal.diagnosticLinkCount
    let waiter ← IO.asTask (if flush then outer.flush else outer.close) .dedicated
    if flush then
      -- The flush reaches the failed worker while its hook is still active.
      waitUntil do return (← Internal.diagnosticLinkCount) > before
      hook.release
      cleanup.waitEntered
    else
      -- Capture the hook at close admission, then let it expire before the
      -- outer worker can retire its child.
      waitUntil do return (← outer.stats).phase == .closing
      hook.release
      cleanup.waitEntered
      let retiring ← Internal.diagnosticLinkCount
      busy.release
      waitUntil do return (← Internal.diagnosticLinkCount) > retiring
    cleanup.release
    expectError (waitTask waiter) "fault" "nested failure waiter"
    expectEq (← reports.get) #[(.append, "asynchronous worker failed: fault"), (.close, "cleanup failed")]
      s!"nested waiter suppressed independent cleanup (flush={flush})"
  finally
    hook.release
    busy.release
    cleanup.release
    discard <| outer.close.toBaseIO
    discard <| inner.close.toBaseIO
  expectNoLinks "nested worker failure retained a link"

private def testTerminalHookSnapshot : IO Unit := do
  let hook ← Gate.new
  let first ← Gate.new
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => do
    reports.modify (·.push d.message)
    if d.message == "original" then hook.enter
  } : RuntimeServices).activate
  let writes ← IO.mkRef (#[] : Array String)
  let child ← DuplicateSuppressor.start {
    name := "sequential"
    append := fun logged => do
      writes.modify (·.push logged.message)
      if logged.message == "first" then first.enter else fail "second failed"
    close := owner.report { component := "sequential", operation := .close, message := "retired" }
  } owner
  let worker ← AsyncAppender.start child.asStarted owner
  let reporting ← IO.asTask (owner.report {
    component := "original", operation := .append, message := "original"
  }) .dedicated
  try
    hook.waitEntered
    let closing ← IO.asTask (worker.closeAfter #[event "first", event "second"]) .dedicated
    first.waitEntered
    hook.release
    waitTask reporting
    first.release
    waitTask closing
    expectEq (← writes.get) #["first", "second"] "both terminal records reached the bare child"
    expectEq (← child.stats).childFailures 1 "second terminal write failed"
    expectEq (← reports.get) #["original", "retired"] "only the terminal writes inherit the hook"
  finally
    hook.release
    first.release
    waitTask reporting
    worker.close

private def testCustomTerminalContext : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let services : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.message) }
  let owner ← services.activate
  let independent ← services.activate
  let report (target : RuntimeServices) (message : String) :=
    target.report { component := "custom", operation := .append, message }
  let writes ← IO.mkRef (#[] : Array (String × Bool))
  let sink : StartedAppender := {
    name := "sink"
    append := fun logged => do
      let active ← waitTask (← IO.asTask owner.diagnosticsSuppressed .dedicated)
      writes.modify (·.push (logged.message, active))
      report owner logged.message
  }
  let saved ← IO.mkRef SuppressionSnapshot.empty
  report { owner with diagnostic := fun _ => do saved.set (← owner.captureSuppression sink) } "hook"
  let snapshot ← saved.get
  let bare := { sink with append := fun _ => throw IO.Error.unexpectedEof }
  let custom := bare.withTerminalBatch fun events => do
    try events.forM bare.appendTerminal finally bare.close
  let some (.unexpectedEof, true) ← owner.attemptObserved #[]
      (owner.closeAfterFor custom #[event "terminal"] snapshot)
    | fail "direct terminal write lost its pending hook"
  let some (.unexpectedEof, false) ← independent.attemptObserved #[]
      (owner.closeAfterFor custom #[event "terminal"] snapshot)
    | fail "direct terminal write suppressed an independent observer"
  -- A bare write can inherit two unrelated hooks. A newer EOF in the same
  -- frame replaces both decisions, while an isolated cleanup replaces neither.
  report { independent with diagnostic := fun _ => do
    saved.set (← independent.captureSuppression sink) } "independent hook"
  let second ← saved.get
  let nested := bare.withTerminalBatch fun events => independent.closeAfterFor custom events second
  let cleanup := discard (owner.rethrowObserved (.unexpectedEof, false) : IO Unit).toBaseIO
  for isolated in [true, false] do
    let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[] <|
        independent.withFailureReporting #[] "inner" .close do
          try owner.closeAfterFor nested #[event "terminal"] snapshot
          finally if isolated then withIsolatedReplays cleanup else cleanup
      | fail "lost the nested terminal EOF"
    expectEq suppressed isolated "nested terminal replay on the outer tree"
    expectEq (← reports.swap #[]) (if isolated then #[] else #[toString IO.Error.unexpectedEof])
      "nested terminal replay on the inner tree"
  expectNoLinks "nested delivery retained a view"
  for suppressed in [true, false] do
    let cached ← cachedFlushEof independent suppressed
    let viewed := cached.withDiagnosticGuards owner
    let writer := { bare with append := fun _ => viewed.flush }
    for (name, write) in [("terminal", writer.appendTerminal),
        ("guarded", (writer.withDiagnosticGuards owner).append)] do
      let custom := bare.withTerminalBatch fun events => events.forM write
      let some (.unexpectedEof, true) ← independent.attemptObserved #[] <|
          owner.withFailureReporting #[] "inner" .close <|
            owner.closeAfterFor custom #[event "terminal"] snapshot
        | fail s!"{name} write lost the cached guard (suppressed={suppressed})"
      expectNoLinks "terminal replay retained the cached appender's view"
  for (guard, expected) in [(owner, true), (independent, false)] do
    let writer := bare.withDiagnosticGuards guard
    let batch := bare.withTerminalBatch fun events => events.forM writer.appendTerminal
    let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[]
        (owner.closeAfterFor batch #[event "terminal"] snapshot)
      | fail "lost guarded terminal write failure"
    expectEq suppressed expected "only a matching writer inherits the pending hook"
  let forwarded := bare.withTerminalBatch bare.closeAfter
  let some (.unexpectedEof, true) ← owner.attemptObserved #[]
      (owner.closeAfterFor forwarded #[event "terminal"] snapshot)
    | fail "the bare terminal write lost its pending hook"
  for batch in [forwarded, custom] do
    let some (.unexpectedEof, true) ← owner.attemptObserved #[] <|
        independent.withFailureReporting #[] "inner" .close <|
          owner.closeAfterFor (batch.withDiagnosticGuards independent) #[event "terminal"] snapshot
      | fail "terminal replay lost the owner after the forwarding link expired"
    expectNoLinks "terminal replay retained the forwarding link"
  let closing := { bare with append := fun _ => pure (), close := throw IO.Error.unexpectedEof }
  let some (.unexpectedEof, false) ← owner.attemptObserved #[]
      (owner.closeAfterFor (closing.withTerminalBatch closing.closeAfter) #[event "terminal"] snapshot)
    | fail "the bare close inherited the terminal write's hook"

  let spec := AppenderSpec.custom "retiring" fun _ => pure {
    append := fun _ => pure ()
    close := throw IO.Error.unexpectedEof
  }
  let retired ← IO.mkRef (#[] : Array Diagnostic)
  let runtime ← ({
    appenders := #[spec]
    services := { owner with diagnostic := fun d => retired.modify (·.push d) }
  } : Loggers.LogConfig).start
  let retiring := sink.withTerminalBatch fun _ => runtime.close
  let some (.unexpectedEof, false) ← owner.attemptObserved #[]
      (owner.closeAfterFor retiring #[] snapshot)
    | fail "the pending hook suppressed same-thread runtime retirement"
  let some (.unexpectedEof, false) ← owner.attemptObserved #[] runtime.close
    | fail "runtime cached a suppressed retirement failure"
  expectEq (← retired.get)
    #[{ component := spec.name, operation := .close, message := toString IO.Error.unexpectedEof }]
    "independent runtime retirement reported once"

  let nested := (sink.withDiagnosticGuards owner).withTerminalBatch fun _ =>
    throw IO.Error.unexpectedEof
  let custom := sink.withTerminalBatch fun events => do
    let .error .unexpectedEof ← (nested.tryCloseAfter #[]).toBaseIO | fail "lost nested callback EOF"
    expect (!(← owner.diagnosticsSuppressed)) "the pending hook was active between deliveries"
    report owner "direct"
    report independent "independent"
    for logged in events do sink.appendTerminal logged
    routeEvent owner #[sink] (event "route")
    expect (!(← waitTask (← IO.asTask owner.diagnosticsSuppressed .dedicated)))
      "the callback held a hook between deliveries"
    throw IO.Error.unexpectedEof
  let .error .unexpectedEof ← (owner.closeAfterFor custom #[event "terminal"] snapshot).toBaseIO
    | fail "lost custom callback EOF"
  report owner "after"
  expectEq (← writes.get) #[("terminal", true), ("route", true)] "only delivery activates the hook"
  expectEq (← reports.get) #["direct", "independent", "after"] "nested terminal context restoration"

private def testInheritedTerminalHook (failWrite : Bool) : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let diagnostic : Diagnostic := { component := "child", operation := .append, message := "write" }
  let retired := { diagnostic with operation := .close, message := "retired" }
  let writes ← IO.mkRef (#[] : Array String)
  let child ← (AppenderSpec.custom "child" fun _ => pure {
    append := fun logged => do
      writes.modify (·.push logged.message)
      owner.report diagnostic
      if failWrite then throw IO.Error.unexpectedEof
    close := owner.report retired
  }).start owner
  let fallback : RuntimeServices := {}
  let saved ← IO.mkRef SuppressionSnapshot.empty
  let hook := { fallback with diagnostic := fun _ => do saved.set (← fallback.captureSuppression child) }
  hook.report diagnostic
  let snapshot ← saved.get
  expect (!snapshot.isEmpty && !(← fallback.diagnosticsSuppressed)) "fallback hook did not retire"
  let atomic := child.withTerminalBatch fun events => do
    try
      events.forM child.append
      expectEq (← reports.get) #[] "identified terminal write lost the inherited hook"
    finally
      child.close
  let close := fallback.closeAfterFor atomic #[event "terminal"] snapshot
  if failWrite then
    let .error .unexpectedEof ← (owner.withFailureReporting #[] "outer" .close close).toBaseIO
      | fail "identified terminal write lost its EOF"
  else
    close
  expectEq (← writes.get) #["terminal"] "identified terminal delivery"
  expectEq (← reports.get) #[retired] "only retirement reports under an inherited terminal hook"
  expectNoLinks "identified terminal callback retained a view"

private def testWorkerFailureFallback : IO Unit := do
  let fallback : RuntimeServices := {}
  let reports ← IO.mkRef (#[] : Array (String × Bool))
  let owner ← ({ diagnostic := fun d => do
    let guarded ← fallback.diagnosticsSuppressed
    reports.modify (·.push (d.message, guarded))
  } : RuntimeServices).activate
  for (atRequest, atDelivery) in [(false, true), (true, false), (false, false)] do
    let busy ← Gate.new
    let closes ← IO.mkRef 0
    let child : StartedAppender := {
      name := "failed-worker"
      append := fun _ => busy.enter
      quiesce := fail "quiesce failed"
      close := do
        closes.modify (· + 1)
        fail "close failed"
    }
    let worker ← AsyncAppender.start (child.withDiagnosticGuards fallback) owner
    try
      expectEq (← worker.offer (event "block")) .admitted "worker failure blocker"
      busy.waitEntered
      let flushing ← IO.asTask worker.flush .dedicated
      waitUntil do pure ((← worker.stats).pendingFlushes == 1)
      -- Keep the worker busy until the request and its quiescence have returned.
      let request := expectError (discard <| worker.requestFailure (IO.userError "fault"))
        "quiesce failed" "failure request"
      if atRequest then fallback.withDiagnosticsSuppressed request else request
      let deliver := do
        busy.release
        expectError (waitTask flushing) "fault" "queued barrier received worker failure"
        expectError worker.close "fault" "worker failure stays primary"
      if atDelivery then fallback.withDiagnosticsSuppressed deliver else deliver
      expectEq (← closes.get) 1 "failed worker retired its child once"
      expectEq (← worker.stats).closeFailures 1 "failed worker counted cleanup failure"
      let expected := if atRequest || atDelivery then #[] else
        #[("asynchronous worker failed: fault", true), ("quiesce failed", true), ("close failed", true)]
      expectEq (← reports.swap #[]) expected
        s!"worker diagnostics (request: {atRequest}, delivery: {atDelivery})"
      if atRequest || atDelivery then
        let replay (operation : DiagnosticOperation) (action : IO Unit) :=
          expectError (owner.withFailureReporting #[worker.asStarted] worker.name operation action)
            "fault" "cached supervised failure"
        replay .close worker.close
        replay .flush worker.flush
        expectEq (← reports.get) #[] s!"suppressed worker replay (request: {atRequest})"
    finally
      busy.release
      discard <| worker.close.toBaseIO

private def testSuppressorFailureFallback : IO Unit := do
  let fallback : RuntimeServices := {}
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.message) } : RuntimeServices).activate
  let writing ← Gate.new
  let child : StartedAppender := {
    name := "dedup"
    append := fun logged => do
      writing.enter
      fail logged.message
  }
  let suppressor ← DuplicateSuppressor.start (child.withDiagnosticGuards fallback) owner
  try
    let appending ← fallback.withDiagnosticsSuppressed do
      let task ← IO.asTask (suppressor.append (event "suppressed")) .dedicated
      writing.waitEntered
      pure task
    writing.release
    waitTask appending
    expectEq (← reports.get) #[] "suppressor retained fallback through the failed write"
    suppressor.append { event "later" with logger := "another-key" }
    expectEq (← suppressor.stats).childFailures 2 "both suppressor writes failed"
    expectEq (← reports.get) #["later"] "later suppressor failure reports normally"
  finally
    writing.release
    suppressor.close

private def testStartupCleanupFallback : IO Unit := do
  for async in [true, false] do
    let fallback : RuntimeServices := {}
    let reports ← IO.mkRef (#[] : Array (DiagnosticOperation × String))
    let owner ← ({ diagnostic := fun d => reports.modify (·.push (d.operation, d.message)) }
      : RuntimeServices).activate
    let constructing ← Gate.new
    let closing ← Gate.new
    let closes ← IO.mkRef 0
    let base := AppenderSpec.custom "cleanup" fun _ => pure {
      append := fun _ => pure ()
      close := do
        closes.modify (· + 1)
        closing.enter
        fail "cleanup failed"
    }
    let guarded := base.mapStarted fun _ child => pure (child.withDiagnosticGuards fallback)
    let spec := if async then guarded.async else guarded.suppressDuplicates
    let broken := spec.mapStarted fun _ _ => do
      constructing.enter
      fail "decoration failed"
    let start := expectError (discard <| broken.start owner) "decoration failed" "decorator startup"
    -- Only cleanup begins under suppression. End it before close throws, so a
    -- separate scope around just the report would miss the active fallback.
    let starting ← IO.asTask start .dedicated
    constructing.waitEntered
    fallback.withDiagnosticsSuppressed do
      constructing.release
      closing.waitEntered
    closing.release
    waitTask starting
    expectEq (← reports.get) #[] "decorator cleanup retained fallback suppression"
    expectNoLinks "suppressed decorator cleanup retained a view"
    start
    expectEq (← reports.swap #[]) #[(.close, "cleanup failed")] "later decorator cleanup"
    expectNoLinks "decorator cleanup retained a view"

    -- A later acquisition fails after the fallback-bearing appender has started.
    let bad := AppenderSpec.custom "bad" fun _ => fail "acquisition failed"
    let config : Loggers.LogConfig := { appenders := #[spec, bad], services := owner }
    let rollback := expectError (discard <| config.start) "acquisition failed" "startup rollback"
    fallback.withDiagnosticsSuppressed rollback
    expectEq (← reports.get) #[] "startup and rollback observe the acquired appender"
    expectNoLinks "suppressed rollback retained a view"
    rollback
    expectNoLinks "rollback retained a view"
    expectEq (← reports.get) #[(.startup, "acquisition failed"), (.close, "cleanup failed")]
      "later startup and rollback"
    expectEq (← closes.get) 4 "each failed start retires its child once"

private def testStartupAndCleanupDiagnostics : IO Unit := do
  let reports ← IO.mkRef (#[] : Array (DiagnosticOperation × String))
  let services : RuntimeServices := {
    diagnostic := fun d => reports.modify (·.push (d.operation, d.message))
  }
  let base := AppenderSpec.custom "cleanup" fun _ => pure {
    append := fun _ => pure ()
    close := fail "cleanup failed"
  }
  let broken := base.mapStarted fun _ _ => fail "decoration failed"
  let config : Loggers.LogConfig := { appenders := #[broken], services }
  let .error (.userError "decoration failed") ← config.start.toBaseIO
    | fail "cleanup masked the original startup error"
  expectEq (← reports.get) #[(.close, "cleanup failed"), (.startup, "decoration failed")]
    "cleanup and startup failures report independently"

private def testLifecycleFallback : IO Unit := do
  let fallback : RuntimeServices := {}
  let reports ← IO.mkRef (#[] : Array (String × DiagnosticOperation))
  let owner ← ({ diagnostic := fun d => reports.modify (·.push (d.component, d.operation)) }
    : RuntimeServices).activate
  let base := AppenderSpec.custom "sink" fun _ => pure { append := fun _ => pure () }
  let guarded := base.mapStarted fun _ child => pure (child.withDiagnosticGuards fallback)
  let runtime ← ({ appenders := #[guarded], services := owner } : Loggers.LogConfig).start
  runtime.close
  fallback.withDiagnosticsSuppressed (runtime.core.sink (event "rejected"))
  expectEq (← reports.get) #[] "rejection observes the closed appender's fallback"
  runtime.core.sink (event "later")
  expectEq (← reports.swap #[]) #[("runtime", .append)] "later rejection reports normally"

  -- Validation precedes acquisition, so only the services can supply the fallback.
  let child : StartedAppender := { name := "probe", append := fun _ => pure () }
  let inherited ← owner.activateFor (child.withDiagnosticGuards fallback)
  let config : Loggers.LogConfig := {
    appenders := #[base.async { capacity := 0 }]
    services := inherited
  }
  let validate := expectError (discard <| config.start) "capacity must be positive" "validation"
  fallback.withDiagnosticsSuppressed validate
  expectEq (← reports.get) #[] "validation observes inherited fallback"
  validate
  expectEq (← reports.get) #[("sink", .startup)] "later validation reports normally"

private def testPartialStartupGuards : IO Unit := do
  let fallback : RuntimeServices := {}
  let reports ← IO.mkRef (#[] : Array (String × Bool))
  let owner ← ({ diagnostic := fun d => do
    let guarded ← fallback.diagnosticsSuppressed
    reports.modify (·.push (d.message, guarded))
  } : RuntimeServices).activate
  let base := AppenderSpec.custom "partial" fun _ => pure { append := fun _ => pure () }
  let guarded := base.mapStarted fun _ child => pure (child.withDiagnosticGuards fallback)
  let check (spec : AppenderSpec) := do
    let broken := spec.mapStarted fun _ _ => fail "decoration failed"
    let config : Loggers.LogConfig := { appenders := #[broken], services := owner }
    expectError (discard <| config.start) "decoration failed" "partial startup"
  -- The report itself must claim the discovered fallback after cleanup unwinds.
  check guarded
  check base
  expectEq (← reports.get) #[("decoration failed", true), ("decoration failed", false)]
    "startup fallback belongs only to the acquisition that discovered it"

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
  let appender ← AsyncAppender.start child services
  expectError appender.close "close failed" "first failed close"
  expectEq (← appender.stats).phase .failed "failed phase"
  expectEq (← appender.offer (event "late")) (.rejected .failed) "failed rejection"
  expectError appender.close "close failed" "repeated failed close"
  expectEq (← closeCalls.get) 1 "shared failed close result"
  expectEq (← appender.stats).closeFailures 1 "close failure counter"
  expectEq (← diagnosticCalls.get) 0 "explicit close failure diagnostics"

private def testMidFlushSuppression : IO Unit := do
  let callbacks ← IO.mkRef (#[] : Array String)
  let inner : RuntimeServices := { diagnostic := fun d => callbacks.modify (·.push d.message) }
  let outer ← inner.activate
  let forwarding ← Gate.new
  let flushing ← Gate.new
  let base := AppenderSpec.custom "mid-flush" fun _ => pure { append := fun _ => pure () }
  let guarded := base.mapStarted fun _ child => do
    let child := { child with flush := do
      flushing.enter
      fail "worker flush failed" }
    pure (child.withDiagnosticGuards inner)
  let paused := guarded.async.mapStarted fun _ child => pure { child with flush := do
    forwarding.enter
    child.flush }
  let runtime ← ({ appenders := #[paused], services := outer } : Loggers.LogConfig).start
  try
    let task ← IO.asTask runtime.flush .dedicated
    forwarding.waitEntered
    -- Only admission and the beginning of delivery overlap external suppression.
    inner.withDiagnosticsSuppressed do
      forwarding.release
      flushing.waitEntered
    expect (← inner.diagnosticsSuppressed) "worker lost suppression before throwing"
    flushing.release
    expectError (waitTask task) "worker flush failed" "mid-flush failure"
    expectEq (← callbacks.get) #[] "caller retained the worker's suppression"
    expectError runtime.flush "worker flush failed" "later flush"
    expectEq (← callbacks.get) #["worker flush failed"] "later flush reports once"
  finally
    forwarding.release
    flushing.release
    runtime.close

private def testGatedMidFlush : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.message) } : RuntimeServices).activate
  let gate ← Gate.new
  let flush : IO Unit := owner.withFailureReporting #[] "gated" .flush do
    gate.enter
    fail "gated flush failed"
  let task ← IO.asTask flush .dedicated
  gate.waitEntered
  -- Explicit suppression begins and ends entirely inside the other thread's flush.
  owner.withDiagnosticsSuppressed (pure ())
  gate.release
  expectError (waitTask task) "gated flush failed" "explicit mid-flush suppression"
  expectEq (← reports.get) #[] "the waiting observer remembered explicit suppression"
  expectError flush "gated flush failed" "fresh flush observer"
  expectEq (← reports.get) #["gated flush failed"] "later flush reports normally"

private def testLifecycleObserverIsolation : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let services : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.message) }
  let independent ← services.activate
  let peer := ({ name := "peer", append := fun _ => pure () } : StartedAppender)
    |>.withDiagnosticGuards independent
  let failing (name : String) (beforeFlush : RuntimeServices → IO Unit) :=
    let base := AppenderSpec.custom name fun _ => pure {
      append := fun _ => pure ()
      close := fail s!"{name} close"
    }
    base.mapStarted fun owner child => pure { child with flush := do
      beforeFlush owner
      fail s!"{name} flush" }
  let first := failing "first" fun owner =>
    owner.report { component := "first", operation := .flush, message := "first flush" }
  let linked := failing "linked" fun owner =>
    owner.withForwardedSuppression peer (independent.withDiagnosticsSuppressed (pure ()))
  let last := failing "last" fun _ => independent.withDiagnosticsSuppressed (pure ())
  let runtime ← ({ appenders := #[first, linked, last], services } : Loggers.LogConfig).start
  try
    expectError runtime.flush "first flush" "first of multiple flush failures"
    expectEq (← reports.swap #[]) #["first flush", "last flush"]
      "child reports once, a temporary peer suppresses only its own handoff"
  finally
    expectError runtime.close "last close" "first of multiple close failures"
  expectEq (← reports.get) #["last close", "linked close", "first close"]
    "sequential close failures each report once"

private def testHookObserverScope : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.message) } : RuntimeServices).activate
  let peer := ({ name := "peer", append := fun _ => pure () } : StartedAppender)
    |>.withDiagnosticGuards (← ({} : RuntimeServices).activate)
  let recursive ← IO.mkRef false
  let busy ← Gate.new
  let worker ← AsyncAppender.start {
    name := "deferred"
    append := fun logged => do
      if logged.message == "block" then return ← busy.enter
      owner.report { component := "worker", operation := .append, message := "recursive report" }
      fail "recursive delivery"
  } owner
  expectEq (← worker.offer (event "block")) .admitted "hold the worker before the hook"
  busy.waitEntered
  let start ← Gate.new
  let gate ← Gate.new
  let other : IO Unit := do
    start.enter
    owner.withFailureReporting #[] "other" .flush do
      gate.enter
      fail "overlapping"
  let task ← IO.asTask other .dedicated
  let reporting : RuntimeServices := { owner with diagnostic := fun d => do
    reports.modify (·.push d.message)
    let failure? ← owner.attemptObserved #[peer] (fail "recursive")
    recursive.set (failure? matches some (_, true))
    discard <| (owner.withFailureReporting #[] "hook" .flush (fail "nested" : IO Unit)).toBaseIO
    discard <| worker.offer (event "from hook")
    -- Start the other thread's observer while the hook holds its guards.
    start.release
    gate.waitEntered }
  let waiting ← Gate.new
  let prior : IO Unit := owner.withFailureReporting #[] "prior" .close do
    waiting.enter
    fail "already waiting"
  let waiter ← IO.asTask prior .dedicated
  waiting.waitEntered
  try
    let enclosing : IO Unit := owner.withFailureReporting #[] "hook" .append do
      reporting.report { component := "hook", operation := .append, message := "original" }
      gate.release
      expectError (waitTask task) "overlapping" "failure after the hook returns"
      fail "independent"
    expectError enclosing "independent" "same-thread failure after the hook"
    expect (← recursive.get) "observer created by the hook missed its active guard"
    -- The hook has returned, but the independent close is still waiting.
    busy.release
    worker.flush
    expectEq (← worker.stats).appendFailures 1 "the deferred hook delivery failed"
    expectEq (← reports.get) #["original", "independent"]
      "recursive delivery and observers created during the hook stay suppressed"
  finally
    busy.release
    start.release
    gate.release
    waiting.release
    worker.close
  expectError (waitTask waiter) "already waiting" "observer active before the hook"
  expectEq (← reports.get) #["original", "independent", "already waiting"]
    "a hook cannot retroactively suppress a waiting observer"

private def testDeferredExplicitSuppression : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.message) } : RuntimeServices).activate
  let busy ← Gate.new
  let worker ← AsyncAppender.start {
    name := "explicit"
    append := fun logged => if logged.message == "block" then busy.enter else fail "recursive"
  } owner
  try
    expectEq (← worker.offer (event "block")) .admitted "explicit suppression blocker"
    busy.waitEntered
    -- Capture both kinds of claim. Only the restored explicit claim can
    -- trigger the observer, which starts after both original claims end.
    let reporting := { owner with diagnostic := fun _ => owner.withDiagnosticsSuppressed do
      discard <| worker.offer (event "explicit") }
    reporting.report { component := "hook", operation := .append, message := "original" }
    let flush : IO Unit := owner.withFailureReporting #[] "waiting" .flush do
      busy.release
      worker.flush
      fail "waiting"
    expectError flush "waiting" "deferred explicit suppression"
    expectEq (← worker.stats).appendFailures 1 "explicitly suppressed delivery failed"
    expectEq (← reports.get) #[] "a concurrent hook did not erase explicit suppression"
  finally
    busy.release
    worker.close

private def testStartupObserverScope : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.component) } : RuntimeServices).activate
  let child : StartedAppender := { name := "child", append := fun _ => pure () }
  let broken := AppenderSpec.custom "acquire" fun services => do
    let hook := { owner with diagnostic := fun _ => discard <| services.activateFor child }
    hook.report { component := "hook", operation := .append, message := "original" }
    fail "independent startup failure"
  expectError (discard <| broken.startWithFailureReporting owner #[])
    "independent startup failure" "startup observer extended during a hook"
  expectEq (← reports.get) #["acquire"] "guard discovery did not re-announce the hook"

private def testAsyncQuiescenceDiagnostics : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let services : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.message) }
  for (failQuiesce, failClose) in [(true, false), (true, true), (false, true)] do
    let base := AppenderSpec.custom "quiescence" fun _ => pure {
      append := fun _ => pure ()
      close := if failClose then fail "independent close failed" else pure ()
    }
    let spec := base.mapStarted fun owner child => pure { child with
      quiesce := owner.withDiagnosticsSuppressed do
        if failQuiesce then fail "quiescence failed" }
    let runtime ← ({ appenders := #[spec.async], services } : Loggers.LogConfig).start
    let expected := if failQuiesce then "quiescence failed" else "independent close failed"
    match ← runtime.close.toBaseIO with
    | .ok () => fail s!"expected {expected}"
    | .error error => expectEq (toString error) expected "original async shutdown failure"
    let messages ← reports.swap #[]
    if failClose then
      expectEq messages.size 1 "one independent close diagnostic"
      expect (messages[0]!.contains "independent close failed") "lost the independent close failure"
    else
      expectEq messages #[] "suppressed quiescence replay"

private def testCachedQuiescenceObservers : IO Unit := do
  let calls ← IO.mkRef 0
  let owner ← ({ diagnostic := fun _ => calls.modify (· + 1) } : RuntimeServices).activate
  let worker ← AsyncAppender.start {
    name := "cached"
    append := fun _ => pure ()
    quiesce := fail "cached failure"
  } owner
  try
    expectError (owner.withDiagnosticsSuppressed worker.quiesce) "cached failure" "initial quiescence"
    let replay (operation : DiagnosticOperation) (action : IO Unit) :=
      expectError (owner.withFailureReporting #[worker.asStarted] worker.name operation action)
        "cached failure" "cached quiescence replay"
    replay .close worker.quiesce
    replay .close (worker.closeAfter #[event "terminal"])
    replay .close worker.close
    replay .flush worker.flush
    expectEq (← calls.get) 0 "later observers retain the original suppression"
  finally
    discard <| worker.close.toBaseIO

  -- An explicit claim can arrive after a reportable replay, before the
  -- decorator caches the outcome. Both observations must see that claim.
  let loud ← cachedFlushEof owner false
  let other ← ({} : RuntimeServices).activate
  for claim in [false, true] do
    let child : StartedAppender := {
      name := "late claim"
      append := fun _ => pure ()
      quiesce := do
        try loud.flush
        finally if claim then owner.withDiagnosticsSuppressed (pure ())
    }
    let check (label : String) (quiesce close : IO Unit) := do
      try
        for i in [:2] do
          let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[] quiesce
            | fail s!"{label} lost the quiescence EOF"
          expectEq suppressed claim s!"{label} quiescence observation {i + 1} with late claim={claim}"
      finally
        discard <| close.toBaseIO
      expectNoLinks s!"{label} cached quiescence retained a view"
    for (label, services) in [("primary", owner), ("auxiliary", other)] do
      let suppressor ← DuplicateSuppressor.start child services
      check s!"{label} suppressor" suppressor.quiesce suppressor.close
      let worker ← AsyncAppender.start child services
      check s!"{label} worker" worker.quiesce worker.close

private def testReplayThroughReportingAndCleanup : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.component) } : RuntimeServices).activate
  let worker ← AsyncAppender.start {
    name := "replay"
    append := fun _ => pure ()
    quiesce := throw IO.Error.unexpectedEof
    flush := throw (IO.userError "cleanup")
  } owner
  try
    let .error .unexpectedEof ← (owner.withDiagnosticsSuppressed worker.quiesce).toBaseIO
      | fail "expected initial EOF"
    let observe (name : String) (action : IO Unit) :=
      owner.withFailureReporting #[worker.asStarted] name .close action
    let nested := observe "outer" (observe "inner" worker.quiesce)
    let .error .unexpectedEof ← nested.toBaseIO | fail "nested observers lost the original EOF"
    expectEq (← reports.get) #[] "neither observer reports a suppressed replay"
    let cleanup := observe "cleanup" do
      try
        worker.quiesce
      finally
        discard worker.flush.toBaseIO
    let .error .unexpectedEof ← cleanup.toBaseIO | fail "cleanup masked the original EOF"
    expectEq (← worker.stats).flushFailures 1 "cleanup replayed a failing flush"
    expectEq (← reports.get) #[] "a distinct cleanup failure preserves the EOF disposition"
    expectError (observe "flush" worker.flush) "cleanup" "independent flush failure"
    expectEq (← reports.get) #["flush"] "the cleanup error itself is reportable"
  finally
    discard <| worker.close.toBaseIO

private def testDecoratedQuiescenceDiagnostics (asyncOutside : Bool) : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let services : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.message) }
  for (failQuiesce, failClose) in [(true, false), (true, true), (false, true)] do
    let base := AppenderSpec.custom "decorated" fun _ => pure {
      append := fun _ => pure ()
      close := if failClose then fail "independent close failed" else pure ()
    }
    let spec := base.mapStarted fun owner child => pure { child with
      quiesce := owner.withDiagnosticsSuppressed do
        if failQuiesce then fail "quiescence failed" }
    let decorated := if asyncOutside then spec.suppressDuplicates.async else spec.async.suppressDuplicates
    let runtime ← ({ appenders := #[decorated], services } : Loggers.LogConfig).start
    let label := s!"async outside: {asyncOutside}, quiesce: {failQuiesce}, close: {failClose}"
    expectError runtime.close
      (if failQuiesce then "quiescence failed" else "independent close failed") label
    let messages ← reports.swap #[]
    if failClose then
      expectEq messages.size 1 s!"independent close diagnostic ({label})"
      expect (messages[0]!.contains "independent close failed") s!"lost close failure ({label})"
    else
      expectEq messages #[] s!"suppressed quiescence replay ({label})"

private def testNestedCachedQuiescence : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.message) } : RuntimeServices).activate
  for failClose in [false, true] do
    let inner ← AsyncAppender.start {
      name := "nested"
      append := fun _ => pure ()
      quiesce := fail "cached failure"
      close := if failClose then fail "independent close failed" else pure ()
    } owner
    let outer ← AsyncAppender.start inner.asStarted owner
    try
      expectError (owner.withDiagnosticsSuppressed outer.quiesce) "cached failure" "initial quiescence"
      let replay (operation : DiagnosticOperation) (action : IO Unit) :=
        expectError (owner.withFailureReporting #[outer.asStarted] outer.name operation action)
          "cached failure" "nested replay"
      replay .close outer.quiesce
      expectEq (← reports.get) #[] "nested quiescence replay"
      let check (operation : DiagnosticOperation) (action : IO Unit) (label : String) := do
        replay operation action
        let messages ← reports.swap #[]
        if failClose then
          expectEq messages.size 1 s!"nested {label} diagnostic"
          expect (messages[0]!.contains "independent close failed") s!"nested {label} lost close failure"
        else
          expectEq messages #[] s!"nested {label} replay"
      check .close (outer.closeAfter #[event "terminal"]) "closeAfter"
      check .close outer.close "close"
      check .flush outer.flush "flush"
    finally
      discard <| outer.close.toBaseIO

private def testExactErrorReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let services : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.message) }
  let owner ← services.activate
  let independent ← services.activate
  let worker ← AsyncAppender.start {
    name := "exact"
    append := fun _ => pure ()
    quiesce := fail "cached failure"
  } owner
  try
    expectError (owner.withDiagnosticsSuppressed worker.quiesce) "cached failure" "initial quiescence"
    let observed := owner.withFailureReporting #[worker.asStarted] worker.name .close
    let formatted := owner.withFailureReporting #[worker.asStarted] worker.name .close
      worker.quiesce (fun _ => "custom message")
    expectError formatted "cached failure" "formatted replay"
    expectEq (← reports.get) #[] "replay matches the original error before formatting"
    let replace (message : String) : IO Unit := do
      discard <| worker.quiesce.toBaseIO
      fail message
    expectError (observed (replace "distinct failure")) "distinct failure" "different error"
    expectError (independent.withFailureReporting #[] "independent" .close (replace "cached failure"))
      "cached failure" "unrelated observer"
    let internal : IO Unit := do
      let some (_, suppressed) ← owner.attemptQuiesce worker.asStarted | fail "lost cached failure"
      expect suppressed "lost cached suppression"
      fail "cached failure"
    expectError (observed internal) "cached failure" "internal observation"
    expectEq (← reports.get) #["distinct failure", "cached failure", "cached failure"]
      "replay suppression is specific to the public error and its tree"
  finally
    discard <| worker.close.toBaseIO

private def testSameMessageReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.message) } : RuntimeServices).activate
  let worker ← AsyncAppender.start {
    name := "same-message"
    append := fun _ => pure ()
    quiesce := throw IO.Error.unexpectedEof
    flush := throw IO.Error.unexpectedEof
  } owner
  try
    expectError (owner.withDiagnosticsSuppressed worker.quiesce) "end of file" "cache EOF"
    let replace : IO Unit := do
      let .error .unexpectedEof ← worker.quiesce.toBaseIO | fail "expected cached EOF"
      fail "end of file"
    let observed := owner.withFailureReporting #[worker.asStarted] worker.name .close
    expectError (observed worker.quiesce) "end of file" "replay EOF"
    expectEq (← reports.get) #[] "suppressed EOF"
    let .error (.userError "end of file") ← (observed replace).toBaseIO
      | fail "expected independent user error"
    expectEq (← reports.get) #["end of file"] "distinct errors with identical text"
    let supersede : IO Unit := do
      discard <| worker.quiesce.toBaseIO
      worker.flush
    expectError (observed supersede) "end of file" "unsuppressed flush"
    expectEq (← reports.get) #["end of file", "end of file"] "latest replay replaces suppression"
    reports.set #[]
    let nested : IO Unit := do
      let .error .unexpectedEof ← worker.quiesce.toBaseIO | fail "expected cached EOF"
      owner.withFailureReporting #[worker.asStarted] "inner" .flush worker.flush
        (fun _ => "inner flush")
    let .error .unexpectedEof ← (observed nested).toBaseIO | fail "nested flush lost the EOF"
    expectEq (← reports.get) #["inner flush", "end of file"]
      "the inner flush supersedes the outer observer's suppressed EOF"
  finally
    discard <| worker.close.toBaseIO

private def testConcurrentReplayIsolation : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.component) } : RuntimeServices).activate
  let worker ← AsyncAppender.start {
    name := "replay"
    append := fun _ => pure ()
    quiesce := fail "same error"
  } owner
  let gate ← Gate.new
  try
    expectError (owner.withDiagnosticsSuppressed worker.quiesce) "same error" "cache failure"
    let replay := owner.withFailureReporting #[worker.asStarted] worker.name .close do
      gate.enter
      worker.quiesce
    let task ← IO.asTask replay .dedicated
    gate.waitEntered
    -- The unrelated observer is at the head of the same tree's observer list.
    let independent := owner.withFailureReporting #[worker.asStarted] "independent" .close do
      gate.release
      expectError (waitTask task) "same error" "concurrent replay"
      fail "same error"
    expectError independent "same error" "concurrent independent failure"
    expectEq (← reports.get) #["independent"] "only the replaying thread inherits suppression"
  finally
    gate.release
    discard <| worker.close.toBaseIO

private def testSameErrorShutdownSteps : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.message) } : RuntimeServices).activate
  let worker ← AsyncAppender.start {
    name := "same-error"
    append := fun _ => pure ()
    quiesce := fail "same failure"
  } owner
  try
    expectError (owner.withDiagnosticsSuppressed worker.quiesce) "same failure" "cache quiescence"
    -- Forward the cached quiescence through a sequential child with an independent close.
    let sequential : StartedAppender := {
      name := worker.name, append := worker.asStarted.append, quiesce := worker.quiesce
    }
    let child := { sequential with close := fail "same failure" }
    let suppressor ← DuplicateSuppressor.start child owner
    let close := owner.withFailureReporting #[suppressor.asStarted] suppressor.name .close
      suppressor.close
    let expected :=
      "duplicate-suppressor child quiescence failed (same failure) and close failed (same failure)"
    expectError close expected "independent close with identical error"
    expectEq (← reports.get) #[expected] "quiescence replay did not suppress the close step"
  finally
    discard <| worker.close.toBaseIO

private def testFilteredSuppressorReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.message) } : RuntimeServices).activate
  for failClose in [false, true] do
    let writes ← IO.mkRef (#[] : Array String)
    let worker ← AsyncAppender.start {
      name := "filtered-replay"
      append := fun logged => writes.modify (·.push logged.message)
      quiesce := fail "cached failure"
      close := if failClose then fail "independent close failed" else pure ()
    } owner
    let filtered := worker.asStarted.withFilter (.constant .deny)
    let suppressor ← DuplicateSuppressor.start filtered owner
    try
      expectError (owner.withDiagnosticsSuppressed suppressor.quiesce) "cached failure" "quiescence"
      let replay (operation : DiagnosticOperation) (action : IO Unit) := do
        expectError (owner.withFailureReporting #[suppressor.asStarted] suppressor.name operation action)
          "cached failure" "direct suppressor replay"
        let messages ← reports.swap #[]
        if failClose then
          expectEq messages.size 1 "direct suppressor close diagnostic"
          expect (messages[0]!.contains "independent close failed") "lost suppressor close failure"
        else
          expectEq messages #[] "direct suppressor retained suppression"
      replay .close (suppressor.closeAfter #[event "terminal"])
      replay .close suppressor.close
      replay .flush suppressor.flush
      expectEq (← writes.get) #["terminal"] "terminal shutdown bypasses filters"
      expectEq (← worker.stats).terminalAdmitted 1 "filtered worker retained its batch hook"
    finally
      discard <| suppressor.close.toBaseIO

private def testSerializedCloseReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array DiagnosticOperation)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.operation) } : RuntimeServices).activate
  for custom in [true, false] do
    for suppressed in [true, false] do
      let calls ← IO.mkRef (#[] : Array DiagnosticOperation)
      let target : AppenderTarget := {
        append := fun _ => pure ()
        flush := calls.modify (·.push .flush)
        close := do
          calls.modify (·.push .close)
          fail "serialized close failed"
      }
      let child ← if custom then
          (AppenderSpec.custom "custom" fun _ => pure target).start owner
        else do
          let raw ← StartedAppender.serialized "direct" target
          pure (raw.withDiagnosticGuards owner)
      let check (operation : DiagnosticOperation) (action : IO Unit) := do
        let observed := owner.withFailureReporting #[child] child.name operation action
        let .error (.userError "serialized close failed") ← observed.toBaseIO
          | fail s!"{child.name} {repr operation} lost the close error"
        expectEq (← reports.swap #[]) (if suppressed then #[] else #[operation])
          s!"{child.name} {repr operation} diagnostics under suppression={suppressed}"
      if suppressed then
        expectError (owner.withDiagnosticsSuppressed child.close) "serialized close failed"
          "initial suppressed close without a reporting observer"
      else
        check .close child.close
      check .flush child.flush
      check .close child.close
      expectEq (← calls.get) #[.flush, .close] "serialized shutdown runs each step once"

-- End the original claim while the operation is still inside its first callback.
private def releaseAfterSuppression (owner : RuntimeServices) (gate : Gate)
    (action : IO Unit) : IO Unit := do
  let task ← owner.withDiagnosticsSuppressed do
    let task ← IO.asTask action .dedicated
    gate.waitEntered
    pure task
  gate.release
  waitTask task

private def testStartupCleanupEntrySuppression : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let gate ← Gate.new
  let closes ← IO.mkRef 0
  let base := AppenderSpec.custom "cleanup" fun _ => pure {
    append := fun _ => pure ()
    close := closes.modify (· + 1) *> fail "cleanup failed"
  }
  let broken := base.mapStarted fun _ _ => gate.enter *> fail "decoration failed"
  expectError (releaseAfterSuppression owner gate (discard <| broken.start owner))
    "decoration failed" "cleanup replaced the construction error"
  expectEq (← closes.get) 1 "failed construction closed its child"
  expectEq (← reports.get) #[] "cleanup lost the explicit claim held during construction"
  expect (!(← owner.diagnosticsSuppressed)) "cleanup retained the construction claim"
  expectNoLinks "failed construction retained a link"

private def testDirectSerializedSuppression : IO Unit := do
  let reports ← IO.mkRef (#[] : Array DiagnosticOperation)
  let services : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.operation) }
  let gate ← Gate.new
  let report ← IO.mkRef (fun (_ : DiagnosticOperation) => (pure () : IO Unit))
  let child ← StartedAppender.serialized "direct" {
    append := fun _ => do (← report.get) .append
    flush := do
      gate.enter
      (← report.get) .flush
  }
  -- Use the serializer's own guard without installing another wrapper.
  let owner ← services.activateFor child
  report.set fun operation => owner.report { component := child.name, operation, message := "probe" }
  releaseAfterSuppression owner gate child.flush
  expectEq (← reports.get) #[] "direct flush lost explicit suppression inside the callback"
  let saved ← IO.mkRef SuppressionSnapshot.empty
  let capture := { owner with diagnostic := fun _ => do saved.set (← owner.captureSuppression child) }
  capture.report { component := child.name, operation := .append, message := "hook" }
  let forwarded := child.withTerminalBatch fun events => do
    events.forM child.append
    child.close
  let snapshot ← saved.get
  owner.closeAfterFor forwarded #[event "terminal"] snapshot
  expectEq (← reports.get) #[.flush] "only the serialized write inherits the pending hook"

  let failing ← (AppenderSpec.custom "throwing" fun _ => pure {
    append := fun _ => throw IO.Error.unexpectedEof
  }).start owner
  let filtered := failing.withFilter { apply := fun _ => throw IO.Error.unexpectedEof }
  for writer in [filtered, failing] do
    let some (.unexpectedEof, false) ← owner.attemptObserved #[] (writer.append (event "ordinary"))
      | fail "an ordinary write without a pending hook was suppressed"
    let custom := writer.withTerminalBatch fun events => events.forM writer.append
    let some (.unexpectedEof, true) ← owner.attemptObserved #[]
        (owner.closeAfterFor custom #[event "terminal"] snapshot)
      | fail "ordinary serialized append lost the pending delivery hook on throw"
    expect (!(← owner.diagnosticsSuppressed)) "throwing serialized append retained the hook"
  failing.close

private def testGuardedLifecycleSuppression : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.message) } : RuntimeServices).activate
  for (name, invoke) in [("flush", StartedAppender.flush), ("quiesce", StartedAppender.quiesce),
      ("close", StartedAppender.close), ("closeAfter", fun child => child.closeAfter #[])] do
    let gate ← Gate.new
    let probe := gate.enter *> owner.report { component := "guarded", operation := .close, message := name }
    let child := ({ name, append := fun _ => pure (), flush := probe, quiesce := probe, close := probe }
      : StartedAppender).withDiagnosticGuards owner
    releaseAfterSuppression owner gate (invoke child)
    expectEq (← reports.get) #[] s!"guarded {name} lost explicit suppression"
    expect (!(← owner.diagnosticsSuppressed)) s!"guarded {name} retained explicit suppression"

private def testSerializedCloseSuppression (explicit : Bool) : IO Unit := do
  let owner ← ({} : RuntimeServices).activate
  let gate ← Gate.new
  let spec := AppenderSpec.custom "gated" fun _ => pure {
    append := fun _ => pure ()
    flush := gate.enter
    close := throw IO.Error.unexpectedEof
  }
  let child ← spec.start owner
  let startClose := do
    let task ← IO.asTask child.close .dedicated
    gate.waitEntered
    pure task
  let closing ← if explicit then owner.withDiagnosticsSuppressed startClose else do
    let hook ← Gate.new
    let reporting := { owner with diagnostic := fun _ => hook.enter }
    let task ← IO.asTask (reporting.report {
      component := "hook", operation := .append, message := "original"
    }) .dedicated
    hook.waitEntered
    try startClose finally
      hook.release
      waitTask task
  gate.release
  let .error .unexpectedEof ← IO.wait closing | fail "lost serialized close EOF"
  expect (!(← owner.diagnosticsSuppressed)) "serialized close retained suppression after retirement"
  let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[] child.flush
    | fail "serialized close lost its cached EOF"
  expectEq suppressed explicit "only explicit suppression spans serialized flush and close"

private def testSerializedShutdownSteps : IO Unit := do
  let reports ← IO.mkRef (#[] : Array DiagnosticOperation)
  let fallback : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.operation) }
  let acquired ← fallback.activate
  let owner ← fallback.activate
  -- Replay a failure into each step separately, with no live suppression
  -- spanning the enclosing close operation.
  let step (message : String) (suppressed : Bool) : IO Unit :=
    if suppressed then owner.rethrowObserved (IO.userError message, true) else fail message
  for (fSup, cSup) in [(true, false), (false, true), (true, true), (false, false)] do
    let spec := AppenderSpec.custom "steps" fun _ => pure {
      append := fun _ => pure ()
      flush := step "flush failed" fSup
      close := step "close failed" cSup
    }
    let child := (← spec.start acquired).withDiagnosticGuards owner
    let check (services : RuntimeServices) (op : DiagnosticOperation) (action : IO Unit) := do
      let observed := services.withFailureReporting #[] child.name op action
      let .error (.userError message) ← observed.toBaseIO | fail "missing combined shutdown error"
      expectEq message "appender steps failed to flush (flush failed) and close (close failed)"
        "both shutdown errors survive replay"
      expectEq (← reports.swap #[]) (if fSup && cSup then #[] else #[op])
        s!"serialized shutdown with flush suppression={fSup}, close suppression={cSup}"
    check owner .close child.close
    -- A later view must replay through its own scoped fallback.
    let wrapped := child.withDiagnosticGuards fallback
    check fallback .flush wrapped.flush
    check fallback .close wrapped.close

private def testSerializedFallbackWrites : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let fallback : RuntimeServices := {}
  let spec := AppenderSpec.custom "closed" fun _ => pure { append := fun _ => pure () }
  let child := (← spec.start owner).withDiagnosticGuards fallback
  child.close
  let write := child.append (event "again")
  let observed := owner.withFailureReporting #[] child.name .append do
    expectError (fallback.withDiagnosticsSuppressed write) "is closed" "discarded write"
    write
  expectError observed "is closed" "fresh write"
  expectEq (← reports.get)
    #[{ component := child.name, operation := .append, message := "appender closed is closed" }]
    "fresh closed-appender failure inherited the discarded write's suppression"
  expectNoLinks "closed writes retained a fallback view"

private def testRoutedFallbackSibling : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let fallback : RuntimeServices := {}
  let first := AppenderSpec.custom "first" fun _ => pure {
    append := fun logged => if logged.message == "both" then fail "first failed" else pure ()
  }
  let ordinary := AppenderSpec.custom "ordinary" fun _ => pure {
    append := fun _ => fail "ordinary failed"
  }
  let fb := (← first.start owner).withDiagnosticGuards fallback
  let ord ← ordinary.start owner
  for message in ["ordinary", "both"] do
    fallback.withDiagnosticsSuppressed (routeEvent owner #[fb, ord] (event message))
    expectEq (← reports.swap #[])
      #[{ component := ord.name, operation := .append, message := "ordinary failed" }]
      "a routed sibling shared the fallback guard"
  fb.close
  ord.close
  expectNoLinks "routing retained a sibling's view"

private def testConcurrentFallbackRuntimes : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let fallback : RuntimeServices := {}
  let quiescing ← Gate.new
  let reporting ← Gate.new
  let fbA := (AppenderSpec.custom "fbA" fun _ => pure { append := fun _ => pure () }).mapStarted
    fun _ child => pure ({ child with quiesce := quiescing.enter }.withDiagnosticGuards fallback)
  let ordinary := AppenderSpec.custom "ordinary" fun _ => pure {
    append := fun _ => pure ()
    close := fail "ordinary close failed"
  }
  let configA : Loggers.LogConfig := {
    appenders := #[fbA, ordinary]
    services := { diagnostic := fun d => reports.modify (·.push d) }
  }
  let fbB := (AppenderSpec.custom "fbB" fun _ => pure {
    append := fun _ => fail "B failed"
  }).mapStarted fun _ child => pure (child.withDiagnosticGuards fallback)
  let runtimeB ← ({
    appenders := #[fbB]
    services := { diagnostic := fun _ => reporting.enter }
  } : Loggers.LogConfig).start
  let action : Logger [] Unit := fun _ => fail "application failed"
  let shutdown ← IO.asTask (Loggers.run configA action) .dedicated
  quiescing.waitEntered
  let links ← Internal.diagnosticLinkCount
  let delivery ← IO.asTask (runtimeB.core.sink (event "B")) .dedicated
  try
    reporting.waitEntered
    quiescing.release
    expectError (waitTask shutdown) "application failed" "concurrent shutdown"
    expectEq (← reports.get) #[
      { component := ordinary.name, operation := .close, message := "ordinary close failed" },
      { component := "runtime", operation := .close,
        message := "shutdown also failed while preserving the application error: ordinary close failed" }]
      "B's fallback hook claimed A's runtime guard"
    expectEq links 0 "a fallback view created a global link"
  finally
    reporting.release
    waitTask delivery
    runtimeB.close
  expectNoLinks "concurrent runtimes retained a view"

private def testSerializedFallbackClose : IO Unit := do
  let owner ← ({} : RuntimeServices).activate
  let fallback : RuntimeServices := {}
  let spec := AppenderSpec.custom "viewed" fun _ => pure {
    append := fun _ => pure ()
    close := throw IO.Error.unexpectedEof
  }
  let child := (← spec.start owner).withDiagnosticGuards fallback
  for action in [fallback.withDiagnosticsSuppressed child.close, child.flush, child.close] do
    let some (.unexpectedEof, true) ← owner.attemptObserved #[] action
      | fail "serialized shutdown lost the submitting fallback's suppression"
    expectNoLinks "serialized shutdown retained a fallback view"

  -- Siblings share the owner, even when the decorator's child has no guards.
  let bare : StartedAppender := {
    name := "bare", append := fun _ => pure (), close := throw IO.Error.unexpectedEof }
  let checkSibling (ordinary : StartedAppender) := do
    let sibling := { bare with quiesce := do
      let some (.unexpectedEof, false) ← owner.attemptObserved #[ordinary] ordinary.close
        | fail "ordinary sibling inherited the enclosing fallback view" }
    let sibling := (sibling.withDiagnosticGuards owner).withDiagnosticGuards fallback
    fallback.withDiagnosticsSuppressed sibling.quiesce
    let some (.unexpectedEof, false) ← owner.attemptObserved #[] ordinary.flush
      | fail "ordinary sibling cached the enclosing fallback's suppression"
    expectNoLinks "nested sibling retained a fallback view"
  let ordinary ← spec.start owner
  expectNoLinks "serialized sibling acquired a persistent link"
  checkSibling ordinary
  checkSibling (← AsyncAppender.start bare owner).asStarted
  checkSibling (← DuplicateSuppressor.start bare owner).asStarted

  -- The child observes only the owner, so the direct handle must supply
  -- the decorator's identity even without an asStarted wrapper.
  let loud ← cachedFlushEof owner false
  let report := owner.withFailureReporting #[] "child" .close loud.flush
  let checkDirect (label : String) (wrapped : Bool) (started : StartedAppender)
      (close flush : IO Unit) := do
    let close := if wrapped then (started.withDiagnosticGuards fallback).close else close
    let sibling := { bare with quiesce := discard close.toBaseIO }
    let sibling := (sibling.withDiagnosticGuards owner).withDiagnosticGuards fallback
    fallback.withDiagnosticsSuppressed sibling.quiesce
    let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[] flush
      | fail s!"{label} lost its cached EOF"
    expectEq suppressed wrapped s!"{label} fallback suppression with own wrapper={wrapped}"
    expectNoLinks s!"{label} retained a sibling view"
  for wrapped in [false, true] do
    for (step, reporting) in [("close", { bare with close := report }),
        ("quiesce", { bare with quiesce := report, close := pure () })] do
      let suppressor ← DuplicateSuppressor.start reporting owner
      checkDirect s!"direct suppressor {step}" wrapped suppressor.asStarted suppressor.close suppressor.flush
      let worker ← AsyncAppender.start reporting owner
      checkDirect s!"direct worker {step}" wrapped worker.asStarted worker.close worker.flush

  let owned ← spec.start owner
  let .error .unexpectedEof ← (owner.withDiagnosticsSuppressed owned.close).toBaseIO
    | fail "missing owner-suppressed EOF"
  let some (.unexpectedEof, true) ← owner.attemptObserved #[] owned.flush
    | fail "serialized sibling lost its owner's suppression"
  expectNoLinks "owner-suppressed sibling retained a view"

private def testForwardedFallback : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let fallback : RuntimeServices := {}
  let diagnostic : Diagnostic := { component := "owned", operation := .close, message := "child" }
  let other := { diagnostic with component := "sibling" }
  let bare : StartedAppender := { name := "bare", append := fun _ => owner.report diagnostic }
  let sibling := { bare with close := owner.report other }.withDiagnosticGuards owner
  let probe := owner.report diagnostic *> sibling.close
  let scopedFallback ← owner.activateFor (bare.withDiagnosticGuards fallback)
  for (quiesce, expected) in [(owner.report diagnostic, #[]), (probe, #[other])] do
    let child := { bare with quiesce }.withDiagnosticGuards owner
    fallback.withDiagnosticsSuppressed (discard <| scopedFallback.attemptQuiesce child)
    expectEq (← reports.swap #[]) expected "owned quiescence and sibling isolation"
    expectNoLinks "owned quiescence retained a view"
  let ordinary := bare.withDiagnosticGuards owner
  let atomic := ordinary.withTerminalBatch fun _ => throw IO.Error.unexpectedEof
  let close := fallback.closeAfterFor atomic #[]
  for (action, expected) in [(fallback.withDiagnosticsSuppressed close, #[]), (close, #["outer"])] do
    let observed := owner.withFailureReporting #[] "outer" .close action
    let .error .unexpectedEof ← observed.toBaseIO | fail "forwarded atomic close lost its EOF"
    expectEq ((← reports.swap #[]).map (·.component)) expected "forwarded atomic close suppression"
    expectNoLinks "forwarded atomic close retained a view"
  let cleanup (child : StartedAppender) := do
    let broken : IO Unit := scopedFallback.withStartupCleanup child fun _ => fail "construction failed"
    fallback.withDiagnosticsSuppressed (expectError broken "construction failed" "startup cleanup")
  cleanup ({ bare with close := owner.report diagnostic }.withDiagnosticGuards owner)
  expectEq (← reports.swap #[]) #[] "inherited cleanup fallback"
  let child := { bare with close := probe }
  for child in [child, child.withDiagnosticGuards owner] do
    cleanup child
    expectEq (← reports.swap #[]) #[other] "startup cleanup sibling"
    expectNoLinks "startup cleanup retained a view"

  -- A filter adds a write wrapper even to a bare child. Its lifecycle
  -- operations still call the bare callbacks directly.
  let filtered := ({ child with append := fun _ => probe }.withFilter (.constant .neutral))
    |>.withFilter (.constant .neutral)
  let checkFilter (started : StartedAppender) := do
    fallback.withDiagnosticsSuppressed do
      started.append (event "filtered")
      started.flush
      started.close
    expectEq (← reports.swap #[]) #[other, other] "filtered delivery and close siblings"
    expectNoLinks "filtered child retained a view"
  checkFilter (← AsyncAppender.start filtered scopedFallback).asStarted
  checkFilter (← DuplicateSuppressor.start filtered scopedFallback).asStarted

  let calls ← IO.mkRef (#[] : Array String)
  let record (message : String) := calls.modify (·.push message) *> probe
  let sequential := { bare with
    append := fun logged => record logged.message
    quiesce := record "quiesce"
    close := record "close" }
  for batch in [#[], #[event "last"]] do
    let check (label : String) (child : StartedAppender) (expected : Array String) := do
      let close (decorator : String) (started : StartedAppender) := do
        fallback.withDiagnosticsSuppressed (fallback.closeAfterFor started batch)
        expectEq (← calls.swap #[]) expected s!"{decorator} {label} callbacks"
        expectEq (← reports.swap #[]) (Array.replicate expected.size other)
          s!"{decorator} {label} fallback and sibling isolation ({batch.size} writes)"
        expectNoLinks s!"{decorator} {label} retained a view"
      close "worker" (← AsyncAppender.start child owner).asStarted
      close "suppressor" (← DuplicateSuppressor.start child owner).asStarted
      let inner ← AsyncAppender.start child owner
      close "nested" (← DuplicateSuppressor.start inner.asStarted owner).asStarted
    for child in [sequential.withDiagnosticGuards owner, sequential] do
      let atomic := child.withTerminalBatch fun events => record s!"atomic {events.size}"
      check "atomic" atomic #["quiesce", s!"atomic {batch.size}"]
      check "sequential" child ((#["quiesce"] ++ batch.map (·.message)).push "close")

private def testBareSiblingViews : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let route ← ({} : RuntimeServices).activate
  let fallback : RuntimeServices := {}
  let diagnostic : Diagnostic := { component := "bare", operation := .append, message := "child" }
  let report := owner.report diagnostic
  let bare : StartedAppender := { name := "bare", append := fun _ => report, flush := report, close := report }
  let check (label : String) (action : IO Unit) (expected : Array Diagnostic := #[diagnostic]) := do
    let caller := { bare with name := "caller", append := fun _ => action }
    let caller := (caller.withDiagnosticGuards owner).withDiagnosticGuards fallback
    fallback.withDiagnosticsSuppressed (caller.append (event "nested"))
    expectEq (← reports.swap #[]) expected s!"bare sibling {label}"
    expectNoLinks s!"bare sibling {label} retained a view"
  let write := { bare with close := pure () }
  check "terminal write" (route.closeAfterFor write #[event "last"])
  check "terminal close" (route.closeAfterFor bare #[])
  check "direct append" (bare.appendTerminal (event "last"))
  check "filtered append" ((bare.withFilter (.constant .neutral)).append (event "nested"))
  check "direct terminal write" (write.closeAfter #[event "last"])
  check "direct terminal close" (bare.closeAfter #[])
  let atomic := bare.withTerminalBatch fun _ => report
  check "atomic close" (route.closeAfterFor atomic #[])
  check "direct atomic close" (discard <| atomic.tryCloseAfter #[])
  check "startup" (route.withStartupCleanup bare fun _ => report)
  check "cleanup" (expectError (route.withStartupCleanup bare fun _ => fail "broken") "broken" "cleanup")
  check "flush" (discard <| route.attemptObserved #[bare] bare.flush)
  check "close" (discard <| route.attemptObserved #[bare] bare.close)
  check "independent observer" (route.withFailureReporting #[] bare.name .flush bare.flush)
  check "own observer" (owner.withFailureReporting #[] bare.name .flush bare.flush) #[]

private def testDirectDecoratorAppend : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let fallback : RuntimeServices := {}
  let diagnostic : Diagnostic := { component := "bare", operation := .append, message := "child" }
  let bare : StartedAppender := { name := "bare", append := fun _ => owner.report diagnostic }
  let check (label : String) (started : StartedAppender) (append : LogEvent → IO Unit)
      (expected : Array Diagnostic := #[diagnostic]) := do
    let sibling := AppenderSpec.custom "sibling" fun _ => pure {
      append := fun logged => do
        owner.report { diagnostic with component := "sibling" }
        owner.reportFor #[] { diagnostic with component := "scoped sibling" }
        discard <| owner.attemptObserved #[] (fail "sibling") (some ("observed sibling", .append))
        append logged
        started.flush
    }
    let sibling := (← sibling.start owner).withDiagnosticGuards fallback
    try
      fallback.withDiagnosticsSuppressed (sibling.append (event "direct"))
      expectEq (← reports.swap #[]) expected s!"{label} inherited a sibling's fallback"
      -- A mismatching sibling must also shadow a matching outer view.
      let nested := { started with append := sibling.append }.withDiagnosticGuards fallback
      fallback.withDiagnosticsSuppressed (nested.append (event "nested"))
      expectEq (← reports.swap #[]) expected s!"{label} inherited a view past a sibling"
      let wrapped := started.withDiagnosticGuards fallback
      fallback.withDiagnosticsSuppressed (wrapped.append (event "wrapped"))
      started.flush
      expectEq (← reports.swap #[]) #[] s!"{label} lost its own fallback"
    finally
      sibling.close
      started.close
    expectNoLinks s!"{label} retained a submitting view"
  let ordinary := bare.withDiagnosticGuards owner
  let route ← ({ diagnostic := owner.diagnostic } : RuntimeServices).activate
  check "ordinary" ordinary ordinary.append
  check "routed ordinary" ordinary (routeEvent owner #[ordinary])
  -- Neither callback has a serializer identity. Only a direct wrapper
  -- can pass its fallback to the next guard layer.
  for (label, append) in [("direct", ordinary.append), ("routed", routeEvent owner #[ordinary]),
      ("independently guarded", (bare.withDiagnosticGuards route).append)] do
    let caller := { bare with name := "caller", append }
    let wrap := fun (child : StartedAppender) =>
      (child.withDiagnosticGuards owner).withDiagnosticGuards fallback
    fallback.withDiagnosticsSuppressed ((wrap caller).append (event "nested"))
    expectEq (← reports.swap #[]) #[diagnostic] s!"{label} unidentified sibling"
    let filtered := wrap (caller.withFilter (.constant .deny))
    fallback.withDiagnosticsSuppressed (filtered.closeAfter #[event "terminal"])
    expectEq (← reports.swap #[]) #[diagnostic] s!"{label} sibling inside an unfiltered terminal write"
  -- A bare child has no guard layer of its own to shadow the caller's view.
  let second := { diagnostic with component := "second" }
  let bare2 := { bare with name := second.component, append := fun _ => owner.report second }
  let scopedFallback ← owner.activateFor (bare.withDiagnosticGuards fallback)
  for (label, services, children, expected) in
      [("single", owner, #[bare], #[diagnostic]), ("pair", owner, #[bare, bare2], #[diagnostic, second]),
       ("independent", route, #[bare], #[diagnostic]),
       ("fallback", fallback, #[bare], #[]), ("scoped fallback", scopedFallback, #[bare], #[])] do
    let caller := { bare with name := "caller", append := routeEvent services children }
    let caller := (caller.withDiagnosticGuards owner).withDiagnosticGuards fallback
    fallback.withDiagnosticsSuppressed (caller.append (event "nested"))
    expectEq (← reports.swap #[]) expected s!"bare routed sibling ({label})"
    expectNoLinks s!"bare route retained a submitting view ({label})"
  -- The owning services already carry the fallback before submission.
  let checkInherited (label : String) (append : LogEvent → IO Unit) (flush close : IO Unit) := do
    try
      fallback.withDiagnosticsSuppressed (append (event "owned"))
      flush
      expectEq (← reports.swap #[]) #[] s!"{label} lost its services' fallback"
    finally
      close
    expectNoLinks s!"{label} retained an owned view"
  let suppressor ← DuplicateSuppressor.start ordinary scopedFallback
  checkInherited "suppressor" suppressor.append suppressor.flush suppressor.close
  let worker ← AsyncAppender.start ordinary scopedFallback
  checkInherited "worker" worker.append worker.flush worker.close
  -- The first unidentified guard layer consumes the wrapper's handoff.
  let sibling := { bare2 with close := owner.report second }.withDiagnosticGuards owner
  let forwarding := { ordinary with append := fun logged => ordinary.append logged *> sibling.append logged }
  let wrapped := forwarding.withDiagnosticGuards fallback
  fallback.withDiagnosticsSuppressed (wrapped.append (event "nested"))
  expectEq (← reports.swap #[]) #[second] "unidentified sibling reused a handoff"
  let filtered := ordinary.withFilters #[Filter.constant .neutral]
  check "filtered ordinary" filtered filtered.append
  let filter : Filter := { apply := fun logged => do
    ordinary.append logged
    return .deny }
  let filtered := (ordinary.withFilter filter).withDiagnosticGuards fallback
  fallback.withDiagnosticsSuppressed (filtered.append (event "filter"))
  expectEq (← reports.swap #[]) #[diagnostic] "filter called an independent sibling"
  let atomic := ordinary.withTerminalBatch fun _ => owner.report diagnostic
  check "atomic sibling" atomic (fun _ => discard <| atomic.tryCloseAfter #[])
  let wrapped := atomic.withDiagnosticGuards fallback
  expect (← fallback.withDiagnosticsSuppressed (wrapped.tryCloseAfter #[])) "atomic hook was skipped"
  expectEq (← reports.swap #[]) #[] "atomic hook lost its own fallback"
  fallback.withDiagnosticsSuppressed (fallback.closeAfterFor atomic #[])
  expectEq (← reports.swap #[]) #[] "atomic hook lost the forwarding owner's fallback"
  let worker ← AsyncAppender.start atomic owner
  fallback.withDiagnosticsSuppressed (fallback.closeAfterFor worker.asStarted #[])
  expectEq (← reports.swap #[]) #[] "forwarded worker atomic close"
  let suppressor ← DuplicateSuppressor.start atomic owner
  fallback.withDiagnosticsSuppressed (fallback.closeAfterFor suppressor.asStarted #[])
  expectEq (← reports.swap #[]) #[] "forwarded suppressor atomic close"
  let suppressor ← DuplicateSuppressor.start atomic scopedFallback
  fallback.withDiagnosticsSuppressed suppressor.close
  expectEq (← reports.swap #[]) #[] "atomic hook lost the suppressor's fallback"
  expectNoLinks "nested calls retained a submitting view"
  let failing := { bare with name := "second", append := fun _ => fail "failed" }
  let failing := failing.withDiagnosticGuards owner
  check "routed pair" ordinary (routeEvent owner #[ordinary, failing])
    #[diagnostic, { component := failing.name, operation := .append, message := "failed" }]
  check "scoped report" ordinary (fun _ => owner.reportFor #[ordinary] diagnostic)
  check "scoped pair" ordinary (fun _ => owner.reportFor #[ordinary, failing] diagnostic)
  let spec := AppenderSpec.custom "child" fun _ => pure { append := bare.append }
  -- The scope carries the child's identity even when routing to a bare sibling.
  let checkRoute (target : StartedAppender → StartedAppender) (expected : Array Diagnostic)
      (label : String) := do
    let mapped := spec.mapStarted fun scope child =>
      pure { child with append := routeEvent scope #[target child] }
    let started ← mapped.start owner
    try
      let wrapped := started.withDiagnosticGuards fallback
      fallback.withDiagnosticsSuppressed (wrapped.append (event "nested"))
      expectEq (← reports.swap #[]) expected label
    finally
      started.close
    expectNoLinks s!"{label} retained a submitting view"
  checkRoute id #[] "mapped child route"
  checkRoute (fun _ => bare) #[diagnostic] "mapped bare route"
  -- A different routing service still targets the same serialized child.
  let failing := AppenderSpec.custom "child" fun _ => pure {
    append := fun _ => fail "child failed"
  }
  let mapped := failing.mapStarted fun _ child =>
    pure { child with append := routeEvent route #[child] }
  let started ← mapped.start owner
  try
    let wrapped := started.withDiagnosticGuards fallback
    fallback.withDiagnosticsSuppressed (wrapped.append (event "nested"))
    expectEq (← reports.swap #[]) #[] "mapped child through another service"
    wrapped.append (event "visible")
    expectEq (← reports.swap #[]) #[{ component := "child", operation := .append, message := "child failed" }]
      "mapped child through another service after suppression"
  finally
    started.close
  expectNoLinks "independent route retained a submitting view"
  for childFirst in [true, false] do
    let both (child sibling : IO Unit) := if childFirst then child *> sibling else sibling *> child
    let mapped := spec.mapStarted fun _ child =>
      pure { child with
        append := fun logged => both (child.append logged) (ordinary.append logged)
        close := both child.close sibling.close }
    let started ← mapped.start owner
    let wrapped := started.withDiagnosticGuards fallback
    try
      fallback.withDiagnosticsSuppressed (wrapped.append (event "nested"))
      expectEq (← reports.swap #[]) #[diagnostic] s!"mapped sibling with child first={childFirst}"
    finally
      fallback.withDiagnosticsSuppressed wrapped.close
    expectEq (← reports.swap #[]) #[second] s!"mapped close with child first={childFirst}"
    expectNoLinks "mapped callback retained a submitting view"
  let routed := spec.mapStarted fun _ child =>
    let transform := { (forwardStarted child) with append := routeEvent owner #[ordinary] }
    pure (transform.withDiagnosticGuards owner)
  let started ← routed.start owner
  try
    let wrapped := started.withDiagnosticGuards fallback
    fallback.withDiagnosticsSuppressed (wrapped.append (event "nested"))
    expectEq (← reports.swap #[]) #[diagnostic] "mapped sibling isolation"
  finally
    started.close
  expectNoLinks "mapped route retained a submitting view"
  let extra ← ({} : RuntimeServices).activate
  let started := (← spec.start owner).withDiagnosticGuards extra
  check "additional owner" started started.append
  let serialized := spec.mapStarted fun _ child =>
    StartedAppender.serialized "forward" {
      append := child.append
      flush := child.flush
      close := child.close
    }
  let started ← serialized.start owner
  check "serialized forwarding" started started.append
  for guarded in [false, true] do
    let reporting := spec.mapStarted fun scope child =>
      let transform := { (forwardStarted child) with append := bare.append }
      pure (if guarded then transform.withDiagnosticGuards scope else transform)
    let started ← reporting.start owner
    check s!"mapped report guarded={guarded}" started started.append
  let reporting := spec.mapStarted fun _ child =>
    let transform := { (forwardStarted child) with append := bare.append }
    pure (transform.withDiagnosticGuards owner)
  let started ← reporting.start owner
  check "owner-only mapped report" started started.append
  for (label, base) in [("mapped forwarding", spec), ("mapped async forwarding", spec.async)] do
    let mapped := base.mapStarted fun _ child =>
      pure ((forwardStarted child).withDiagnosticGuards owner)
    let started ← mapped.start owner
    check label started started.append
  for (label, start) in [("bare", pure bare), ("ordinary", pure ordinary), ("serialized", spec.start owner)] do
    let suppressor ← DuplicateSuppressor.start (← start) owner { allowedPerWindow := 3 }
    check s!"suppressor with {label} child" suppressor.asStarted suppressor.append
    let worker ← AsyncAppender.start (← start) owner
    check s!"worker with {label} child" worker.asStarted worker.append
  -- Terminal writes and retirement each need their own handoff to the child.
  for batch in [#[], #[event "last"]] do
    let closes ← IO.mkRef 0
    let child := ({ bare with
      append := fun _ => pure ()
      close := closes.modify (· + 1) *> owner.report second
    }).withDiagnosticGuards owner
    let checkClose (label : String) (started : StartedAppender) := do
      let wrapped := started.withDiagnosticGuards fallback
      fallback.withDiagnosticsSuppressed (wrapped.closeAfter batch)
      expectEq (← closes.swap 0) 1 s!"{label} owned child close count"
      expectEq (← reports.swap #[]) #[] s!"{label} owned child close with {batch.size} terminal writes"
      expectNoLinks s!"{label} retained a closing view"
    checkClose "worker" (← AsyncAppender.start child owner).asStarted
    checkClose "suppressor" (← DuplicateSuppressor.start child owner).asStarted
  -- Only the owned callback may use the handoff, even on the worker thread.
  let probe := owner.report second *> ordinary.append (event "sibling")
  let child := ({ bare with
    append := fun _ => probe
    flush := probe
    quiesce := probe
    close := probe
  }).withDiagnosticGuards owner
  let checkSibling (label : String) (action : IO Unit) (count := 1) := do
    fallback.withDiagnosticsSuppressed action
    expectEq (← reports.swap #[]) (Array.replicate count diagnostic) s!"{label} sibling isolation"
    expectNoLinks s!"{label} retained a child view"
  checkSibling "forwarded append" (fallback.withForwardedSuppression child (child.append (event "direct")))
  checkSibling "forwarded flush" (Internal.withLifecycleSuppression fallback child fun _ => child.flush)
  let checkOwned (label : String) (started : StartedAppender) := do
    let wrapped := started.withDiagnosticGuards fallback
    checkSibling label (count := 5) do
      wrapped.append (event "ordinary")
      wrapped.flush
      wrapped.quiesce
      wrapped.closeAfter #[event "last"]
  checkOwned "worker" (← AsyncAppender.start child owner).asStarted
  checkOwned "suppressor" (← DuplicateSuppressor.start child owner).asStarted
  owner.withForwardedSuppression bare do
    expect (!(← Internal.diagnosticViewsEmpty)) "a single guard must register its view"
  expectNoLinks "single-guard handoff retained a view"

private def testDirectDecoratorRejection : IO Unit := do
  let owner ← ({} : RuntimeServices).activate
  let fallback : RuntimeServices := {}
  let bare : StartedAppender := { name := "bare", append := fun _ => pure () }
  let check (label : String) (started : StartedAppender) (append : LogEvent → IO Unit) := do
    started.close
    let late := event "late"
    let wrapped := (started.withDiagnosticGuards fallback).append late
    let first := fallback.withDiagnosticsSuppressed wrapped
    let some (.userError message, true) ← owner.attemptObserved #[] first
      | fail s!"{label} lost the wrapped rejection's suppression"
    let some (.userError fresh, suppressed) ← owner.attemptObserved #[] (do
        expectError first message "discarded rejection"
        append late)
      | fail s!"{label} lost the direct rejection"
    expectEq fresh message s!"{label} rejection error"
    expectEq suppressed false s!"{label} reused a discarded rejection's suppression"
    expectNoLinks s!"{label} rejection retained a view"
  let suppressor ← DuplicateSuppressor.start bare owner
  check "suppressor" suppressor.asStarted suppressor.append
  let worker ← AsyncAppender.start bare owner
  check "worker" worker.asStarted worker.append

private def testNestedGuardedReplay : IO Unit := do
  let owner ← ({} : RuntimeServices).activate
  let other ← ({} : RuntimeServices).activate
  let fallback : RuntimeServices := {}
  for expected in [true, false] do
    let cached ← cachedFlushEof owner expected
    let writer : StartedAppender := { name := "writer", append := fun _ => cached.flush }
    let writer := writer.withDiagnosticGuards owner
    let bare : StartedAppender := {
      name := "forward"
      append := writer.append
      flush := cached.flush
      quiesce := cached.flush
      close := cached.flush
    }
    let guarded := bare.withDiagnosticGuards fallback
    let nested := guarded.withDiagnosticGuards owner
    let direct := guarded.withTerminalBatch fun _ => cached.flush
    let atomic := guarded.withTerminalBatch fun _ => guarded.flush
    let deep := guarded.withTerminalBatch fun _ => atomic.closeAfter #[]
    for (label, child) in [("direct", direct), ("guarded", atomic), ("nested", deep)] do
      let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[] (owner.closeAfterFor child #[])
        | fail s!"{label} atomic callback lost the cached EOF"
      expectEq suppressed expected s!"{label} atomic callback changed the cached decision"
      expectNoLinks s!"{label} atomic callback retained a view"
    let serialized ← StartedAppender.serialized "forward" {
      append := fun _ => cached.flush
      flush := cached.flush
    }
    let serialized := serialized.withDiagnosticGuards fallback
    let wrapped := serialized.withDiagnosticGuards owner
    for (label, action) in [("flush", nested.flush), ("append", nested.append (event "write")),
        ("quiesce", nested.quiesce), ("close", nested.close),
        ("owner sequential close", owner.closeAfterFor guarded #[]),
        ("fallback sequential close", guarded.closeAfter #[]),
        ("forwarded sequential close", owner.withForwardedSuppression guarded (guarded.closeAfter #[])),
        ("serialized append", wrapped.append (event "write")), ("serialized flush", wrapped.flush),
        ("serialized close", serialized.close), ("serialized replay", wrapped.flush)] do
      let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[] action
        | fail s!"nested {label} lost the cached EOF"
      expectEq suppressed expected s!"nested {label} changed the owner's cached decision"
      expectNoLinks s!"nested {label} retained a view"
    -- An enclosing fallback claim must not become a cached owner claim
    -- when an independent serializer retires inside that callback.
    let sibling ← StartedAppender.serialized "sibling" { append := bare.append, flush := cached.flush }
    let cleanup := { bare with quiesce := discard sibling.close.toBaseIO }
    let cleanup := (cleanup.withDiagnosticGuards owner).withDiagnosticGuards fallback
    fallback.withDiagnosticsSuppressed cleanup.quiesce
    let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[] sibling.flush
      | fail "sibling lost its cached EOF"
    expectEq suppressed expected "sibling cached the enclosing fallback claim"
    -- The unrelated probe carries the escaping replay. Its own decision
    -- is reportable and the owner's decision survives a second capture.
    let prior ← cachedFlushEof other (!expected)
    let some relayed ← Internal.attemptWithDisposition other #[] (do
        discard prior.flush.toBaseIO
        nested.flush)
      | fail "nested flush lost the unrelated observer's EOF"
    let some (.unexpectedEof, false) ← other.attemptObserved #[] (relayed.rethrow other)
      | fail "nested flush retained an unrelated discarded decision"
    let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[] (relayed.rethrow other)
      | fail "nested flush lost the owner's EOF"
    expectEq suppressed expected "nested flush lost the unmatched owner's decision"
    expectNoLinks "nested flush retained an unrelated view"

private def testSerializedReplayParticipants : IO Unit := do
  let owner ← ({} : RuntimeServices).activate
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let independent ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let cached ← cachedFlushEof independent true
  let viewed := cached.withDiagnosticGuards owner
  let spec := AppenderSpec.custom "forwarding" fun _ => pure {
    append := fun _ => pure ()
    close := viewed.flush
  }
  for decorated in [spec, spec.async, spec.suppressDuplicates] do
    let child ← decorated.start owner
    for action in [child.close, child.flush, child.close] do
      let some (.unexpectedEof, true) ← independent.attemptObserved #[] action
        | fail "serialized close lost the original participant"
      expectNoLinks "serialized replay retained the forwarding view"

  let flushing := spec.mapStarted fun _ child => pure { child with flush := viewed.flush }
  for decorated in [flushing.async, flushing.suppressDuplicates] do
    let child ← decorated.start owner
    let result ← independent.attemptObserved #[] child.flush
    discard <| child.close.toBaseIO
    let some (.unexpectedEof, true) := result
      | fail "open decorator flush lost the original participant"
    expectNoLinks "decorator flush retained the forwarding view"

  let quiet ← cachedFlushEof owner true
  let loud ← cachedFlushEof owner false
  -- The fallback probe sees only the discarded EOF. The serializer sees both.
  let fallback : RuntimeServices := {}
  let cache := AppenderSpec.custom "cache" fun _ => pure {
    append := fun _ => pure ()
    close := do
      discard (quiet.withDiagnosticGuards fallback).flush.toBaseIO
      loud.flush
  }
  let child ← cache.start owner
  let some (.unexpectedEof, _) ← fallback.attemptObserved #[] child.close
    | fail "serialized close lost its EOF"
  let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[] child.flush
    | fail "serialized flush lost the cached EOF"
  expectEq suppressed false "serialized close cached stale fallback suppression"
  expectNoLinks "serialized close retained the fallback view"

  -- Only the close step involved the independent observer.
  let both := AppenderSpec.custom "both" fun _ => pure {
    append := fun _ => pure ()
    flush := quiet.flush
    close := viewed.flush
  }
  let eof := toString IO.Error.unexpectedEof
  let combined := IO.userError s!"appender both failed to flush ({eof}) and close ({eof})"
  let check (expected : IO.Error) (ownerSuppressed : Bool) (close flush : IO Unit) := do
    for action in [close, flush, close] do
      let some (error, false) ← independent.attemptObserved #[] (do
          discard <| (independent.rethrowObserved (expected, true) : IO Unit).toBaseIO
          action)
        | fail "serialized close left a stale replay on a partial participant"
      expectEq (toString error) (toString expected) "combined shutdown error"
      let some (_, suppressed) ← owner.attemptObserved #[] close
        | fail "missing shutdown replay for the common participant"
      expectEq suppressed ownerSuppressed "common participant's shutdown decision"
      expectNoLinks "combined serialized replay retained the forwarding view"
  for decorated in [both, both.async, both.suppressDuplicates] do
    let child ← decorated.start owner
    check combined true child.close child.flush
    let wrapped := child.withDiagnosticGuards independent
    check combined true wrapped.close wrapped.flush
    -- The new link cannot carry suppression through the partial participant.
    let peer ← ({} : RuntimeServices).activate
    let bridge : StartedAppender := { name := "bridge", append := fun _ => pure () }
    independent.withForwardedSuppression (bridge.withDiagnosticGuards peer) do
      let some (_, false) ← peer.attemptObserved #[] wrapped.flush
        | fail "cached replay promoted a peer of a partial participant"
    let linked := bridge.withDiagnosticGuards independent
    -- Each write is reportable to the independent observer. The owner
    -- stays quiet only if it suppressed both failures.
    let sequential := { linked with append := fun _ => wrapped.flush }
    let batch := #[event "first", event "second"]
    let some (_, suppressed) ← owner.attemptObserved #[] (sequential.closeAfter batch)
      | fail "lost combined terminal failure"
    expect suppressed "two partial rethrows erased common suppression"
    let some (_, false) ← independent.attemptObserved #[] (sequential.closeAfter batch)
      | fail "two partial rethrows suppressed the partial participant"
    for message in ["first", "second"] do
      let mixed := { linked with append := fun logged =>
        if logged.message == message then loud.flush else wrapped.flush }
      let some (_, false) ← owner.attemptObserved #[] (mixed.closeAfter batch)
        | fail s!"partial rethrow masked a reportable {message} write"
    expectNoLinks "sequential rethrows retained a view"
    -- Cache both steps before the owner starts observing the shutdown.
    let quiesce? ← Internal.attemptWithDisposition independent #[linked] wrapped.flush
    let close? ← Internal.attemptLifecycle independent linked .close wrapped.close
    let .error shutdown := Internal.combineShutdownFailures "partial" quiesce? close?
      | fail "lost partial shutdown failures"
    let some (_, true) ← owner.attemptObserved #[] (shutdown.rethrow independent)
      | fail "reporting the partial shutdown lost the common participant"
    expectEq (← reports.swap #[])
      #[{ component := linked.name, operation := .close, message := toString combined }]
      "only the reporting attempt emits a diagnostic"
    -- The common observer can begin before or after the forwarding link.
    let report := independent.withFailureReporting #[] "partial" .flush (α := Unit)
    let rethrow := report wrapped.flush
    let atomic := linked.withTerminalBatch fun _ => wrapped.flush
    for attempt in [owner.withForwardedSuppression linked (owner.attemptObserved #[] rethrow),
        owner.attemptObserved #[] (owner.withForwardedSuppression linked rethrow),
        owner.withForwardedSuppression linked (owner.attemptObserved #[] (report (atomic.closeAfter #[])))] do
      let some (error, suppressed) ← attempt
        | fail "partial rethrow lost the combined failure"
      expectEq (toString error) (toString combined) "partial rethrow preserved the error"
      expectEq (← reports.swap #[])
        #[{ component := "partial", operation := .flush, message := toString combined }]
        "partial participant reports exactly once"
      expectEq suppressed true "partial rethrow overwrote common suppression"
    -- Only the partial observer saw this claim. It ends before the atomic
    -- hook links the participants, so the owner must rely on the replay.
    let some (_, true) ← owner.attemptObserved #[] (report do
        independent.withDiagnosticsSuppressed (pure ())
        atomic.closeAfter #[])
      | fail "a suppressed partial rethrow lost the common decision"
    expectEq (← reports.swap #[]) #[] "partial observer lost its own claim"
    expectNoLinks "rewrapped replay retained the partial participant"
  let runtime ← ({ appenders := #[both], services := owner } : Loggers.LogConfig).start
  check combined true runtime.close runtime.flush

  -- The decorators also aggregate a separately observed quiescence with
  -- close. The independent guard took part only in close in either case.
  for suppressed in [true, false] do
    let quiescing ← cachedFlushEof owner suppressed
    let failing := spec.mapStarted fun _ child => pure { child with quiesce := quiescing.flush }
    for (component, decorated) in [("asynchronous", failing.async),
        ("duplicate-suppressor", failing.suppressDuplicates)] do
      let child ← decorated.start owner
      let error := IO.userError s!"{component} child quiescence failed ({eof}) and close failed ({eof})"
      check error suppressed child.close child.flush

private def testSequentialTerminalReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array DiagnosticOperation)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.operation) } : RuntimeServices).activate
  let cached (message : String) (suppressed : Bool) : IO StartedAppender := do
    let spec := AppenderSpec.custom "cached" fun _ => pure {
      append := fun _ => pure ()
      flush := fail message
    }
    let child ← spec.start owner
    expectError (if suppressed then owner.withDiagnosticsSuppressed child.close else child.close)
      message "cache terminal failure"
    return child
  for (aSup, laterSup, cSup) in
      [(true, true, true), (false, true, true), (true, false, true), (true, true, false)] do
    let first ← cached "first failed" aSup
    let later ← cached "later failed" laterSup
    let closing ← cached "close failed" cSup
    let child : StartedAppender := {
      name := "sequential"
      append := fun logged => if logged.message == "first" then first.flush else later.flush
      close := closing.close
    }
    for child in [child.withDiagnosticGuards owner, child] do
      let worker ← AsyncAppender.start child owner
      let check (op : DiagnosticOperation) (action : IO Unit) := do
        let observed := owner.withFailureReporting #[worker.asStarted] worker.name op action
        let .error (.userError message) ← observed.toBaseIO | fail "missing terminal shutdown error"
        expectEq message
          "appender sequential failed to deliver a terminal record (first failed) and close (close failed)"
          "sequential shutdown preserves the first write error and close error"
        expectEq (← reports.swap #[]) (if aSup && laterSup && cSup then #[] else #[op])
          s!"terminal suppression for {repr op}: first={aSup}, later={laterSup}, close={cSup}"
      check .close (worker.closeAfter #[event "first", event "later"])
      check .close worker.close
      check .flush worker.flush
      expectEq (← worker.stats).closeFailures 1 "sequential shutdown failure cached once"

private def testBareCloseAfterReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let other ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let eof := toString IO.Error.unexpectedEof
  let nested (bare : StartedAppender) (batch : Array LogEvent) (expected : Diagnostic)
      (ownerSuppressed otherSuppressed : Bool) := do
    let calls ← IO.mkRef (#[] : Array String)
    let record (label : String) := do
      expectEq (← Internal.diagnosticLinkCount) 0 "bare shutdown linked independent observers during a step"
      expect (!(← Internal.diagnosticViewsEmpty)) "bare shutdown omitted its shadowing view"
      calls.modify (·.push label)
    let bare := { bare with
      append := fun logged => record logged.message *> bare.append logged
      close := record "close" *> bare.close }
    let observed := owner.withFailureReporting #[bare] bare.name .close <|
      other.withFailureReporting #[] "other" .close (bare.closeAfter batch)
    match ← observed.toBaseIO with
    | .error .unexpectedEof => expectEq expected.message eof "nested bare EOF"
    | .error (.userError message) =>
        expect (expected.message != eof) "nested bare EOF changed constructor"
        expectEq message expected.message "nested combined bare shutdown error"
    | _ => fail "lost nested bare closeAfter failure"
    expectEq (← calls.get) ((batch.map (·.message)).push "close") "bare steps ran once in order"
    let inner := if otherSuppressed then #[] else #[{ expected with component := "other" }]
    expectEq (← reports.swap #[]) (if ownerSuppressed then inner else inner.push expected)
      s!"nested bare closeAfter with {batch.size} writes, owner={ownerSuppressed}, other={otherSuppressed}"
    owner.withDiagnosticsSuppressed do
      expect (!(← other.diagnosticsSuppressed)) "bare shutdown linked owner and other"
    expectNoLinks "nested bare shutdown retained a view link"
  for cSup in [true, false] do
    let closing ← cachedFlushEof owner cSup
    let bare : StartedAppender := {
      name := "bare"
      append := fun _ => pure ()
      close := closing.close
    }
    for batch in [#[], #[event "terminal"]] do
      let observed := owner.withFailureReporting #[bare] bare.name .close (bare.closeAfter batch)
      let .error .unexpectedEof ← observed.toBaseIO | fail "bare closeAfter lost the cached EOF"
      let expected : Diagnostic := { component := bare.name, operation := .close, message := eof }
      expectEq (← reports.swap #[]) (if cSup then #[] else #[expected])
        s!"bare closeAfter with {batch.size} writes and close suppression={cSup}"
      nested bare batch expected cSup false
      let viewed := { bare with close := (closing.withDiagnosticGuards other).close }
      nested viewed batch expected cSup cSup
      let guarded := viewed.withDiagnosticGuards other
      let some (.unexpectedEof, quiet) ← owner.attemptObserved #[] (guarded.closeAfter batch)
        | fail "guarded sequential shutdown lost the cached EOF"
      expectEq quiet cSup "guarded sequential shutdown lost the temporary view's disposition"
      expectNoLinks "guarded sequential shutdown retained a view link"
      owner.withDiagnosticsSuppressed do
        let unrelated := other.withFailureReporting #[] "unrelated" .close
          (throw IO.Error.unexpectedEof : IO Unit)
        let .error .unexpectedEof ← unrelated.toBaseIO | fail "lost independent EOF"
        expectEq (← reports.swap #[]) #[{ expected with component := "unrelated" }]
          "a former view suppressed an independent failure"
      let otherClose ← cachedFlushEof other cSup
      nested { bare with close := otherClose.close } batch expected false cSup

    -- Identical EOFs belong to distinct steps. Either unsuppressed step must
    -- make the combined error reportable.
    for aSup in [true, false] do
      let writing ← cachedFlushEof owner aSup
      let bare := { bare with append := fun _ => writing.flush }
      let observed := owner.withFailureReporting #[bare] bare.name .close
        (bare.closeAfter #[event "terminal"])
      let .error (.userError message) ← observed.toBaseIO | fail "missing combined bare close error"
      expectEq message s!"appender bare failed to deliver a terminal record ({eof}) and close ({eof})"
        "bare closeAfter preserved both failures"
      let expected : Diagnostic := { component := bare.name, operation := .close, message }
      expectEq (← reports.swap #[]) (if aSup && cSup then #[] else #[expected])
        s!"bare closeAfter with write suppression={aSup}, close suppression={cSup}"
      nested bare #[event "terminal"] expected (aSup && cSup) false
      let otherClose ← cachedFlushEof other cSup
      nested { bare with close := otherClose.close } #[event "terminal"] expected false false
      -- A temporary view shares just one step or both. Only an observer
      -- that suppressed every failure may stay quiet on the combined error.
      let otherWrite ← cachedFlushEof other aSup
      let sharedClose := (closing.withDiagnosticGuards other).close
      let mixed := { bare with append := fun _ => otherWrite.flush, close := sharedClose }
      nested mixed #[event "terminal"] expected false (aSup && cSup)
      nested { bare with close := sharedClose } #[event "terminal"] expected (aSup && cSup) false
      let shared := { mixed with append := fun _ => (writing.withDiagnosticGuards other).flush }
      nested shared #[event "terminal"] expected (aSup && cSup) (aSup && cSup)
      nested { shared with close := otherClose.close } #[event "terminal"] expected false (aSup && cSup)
      nested { shared with close := closing.close } #[event "terminal"] expected (aSup && cSup) false

  -- A later write with the same EOF must count even when the first write
  -- supplies the final error and close succeeds.
  let first ← cachedFlushEof owner true
  let later ← cachedFlushEof owner false
  let writes : StartedAppender := {
    name := "writes"
    append := fun logged => if logged.message == "first" then first.flush else later.flush
  }
  let expected := { component := writes.name, operation := .close, message := eof : Diagnostic }
  nested writes #[event "first"] expected true false
  nested writes #[event "first", event "later"] expected false false

  let primary ← cachedFlushEof owner false
  let secondary ← cachedFlushEof owner true
  let bare : StartedAppender := {
    name := "discarded"
    append := fun _ => pure ()
    close := secondary.flush
  }
  let observed := owner.withFailureReporting #[] "primary" .flush do
    try
      primary.flush
    finally
      owner.withFailureReporting #[] "inner" .close do
        discard <| (bare.closeAfter #[event "terminal"]).toBaseIO
  let .error .unexpectedEof ← observed.toBaseIO | fail "lost the primary EOF"
  expectEq (← reports.swap #[]) #[{ component := "primary", operation := .flush, message := eof }]
    "a discarded bare close replay must stop at the inner observer"
  let propagated := owner.withFailureReporting #[] "outer" .close <|
    owner.withFailureReporting #[] "inner" .close (bare.closeAfter #[event "terminal"])
  let .error .unexpectedEof ← propagated.toBaseIO | fail "lost the propagated bare EOF"
  expectEq (← reports.get) #[] "a rethrown bare EOF carries suppression to the outer observer"

private def testLatestShutdownReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let services : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.component) }
  let owner ← services.activate
  let other ← services.activate
  let quiet ← cachedFlushEof owner true
  let first ← cachedFlushEof other true
  let bare : StartedAppender := { name := "bare", append := fun _ => pure () }
  let batch := #[event "a", event "b"]
  let writes := { bare with append := fun _ => first.flush }
  let replay := do
    discard (writes.closeAfter batch).toBaseIO
    quiet.flush
  let result ← owner.withFailureReporting #[] "outer" .flush <|
    other.attemptObserved #[] replay (some ("middle", .flush))
  let some (.unexpectedEof, false) := result | fail "discarded batch suppressed the escaping EOF"
  expectEq (← reports.swap #[]) #["middle"] "a later auxiliary EOF supersedes the discarded batch"

  -- When the batch itself escapes, only the auxiliary owner suppressed both
  -- writes. Its decision must survive a round trip through the other owner.
  let writes := { bare with append := fun _ => quiet.flush }
  let observed := owner.withFailureReporting #[] "outer" .flush do
    let some failure ← Internal.attemptWithDisposition other #[] (writes.closeAfter batch)
      | fail "lost the combined bare shutdown failure"
    other.withFailureReporting #[] "middle" .flush (failure.rethrow other)
  let .error .unexpectedEof ← observed.toBaseIO | fail "combined bare shutdown lost the EOF"
  expectEq (← reports.swap #[]) #["middle"] "combined batch retained independent suppression"

  -- The first EOF was discarded. Only the tree of the escaping EOF
  -- suppressed it, regardless of which probe saw it.
  for (earlier, later, auxiliary) in [(first, quiet, true), (quiet, first, false)] do
    let replay := do
      discard earlier.flush.toBaseIO
      later.flush
    let sequential := { bare with close := replay }
    let atomic := bare.withTerminalBatch fun _ => replay
    let writing := { bare with append := fun _ => replay }
    let check (kind : String) (close : IO Unit) (nested : Bool) := do
      let action := if nested then other.withFailureReporting #[] "middle" .flush close else close
      let observed := owner.withFailureReporting #[] "outer" .flush action
      let .error .unexpectedEof ← observed.toBaseIO | fail s!"{kind} lost the escaping EOF"
      let expected := if auxiliary then (if nested then #["middle"] else #[]) else #["outer"]
      expectEq (← reports.swap #[]) expected s!"{kind} replay, auxiliary={auxiliary}, nested={nested}"
      expectNoLinks s!"{kind} replay retained a view"
    for nested in [false, true] do
      check "sequential" (other.closeAfterFor sequential #[]) nested
      check "atomic" (other.closeAfterFor atomic #[]) nested
      check "write" (other.closeAfterFor writing #[event "terminal"]) nested
      check "guarded sequential" ((sequential.withDiagnosticGuards other).closeAfter #[]) nested
      check "guarded atomic" ((atomic.withDiagnosticGuards other).closeAfter #[]) nested
    -- A direct bare shutdown relies on its callers to observe both trees.
    check "bare sequential" (sequential.closeAfter #[]) true
    check "bare atomic" (atomic.closeAfter #[]) true
  -- Clearing the discarded replay must preserve a claim on the primary
  -- observer, even when the claim ends before the escaping rethrow.
  for claimed in [false, true] do
    let replay := do
      discard first.flush.toBaseIO
      if claimed then other.withDiagnosticsSuppressed (pure ())
      quiet.flush
    let result ← owner.withFailureReporting #[] "outer" .flush <| other.attemptObserved #[] replay
    let some (.unexpectedEof, suppressed) := result | fail "lost the observed EOF"
    expectEq suppressed claimed "only the primary observer's live claim survives"
    expectEq (← reports.get) #[] "consumed failures escaped the attempt"
    let result ← owner.withFailureReporting #[] "outer" .flush <|
      other.attemptObserved #[] replay (some ("middle", .flush))
    let some (.unexpectedEof, suppressed) := result | fail "reporting attempt lost the observed EOF"
    let expected := if claimed then #[] else #["middle"]
    expectEq (← reports.swap #[]) expected "reporting attempt used a discarded primary replay"
    expectEq suppressed claimed "reporting attempt lost the primary claim"
    let sink := { bare with name := "middle", append := fun _ => replay }
    owner.withFailureReporting #[] "outer" .append <| routeEvent other #[sink] (event "probe")
    expectEq (← reports.swap #[]) expected "route used a discarded primary replay"
  expectNoLinks "observed replay retained a view"

private def testCachedExplicitReportIsolation : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let services : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.component) }
  let owner ← services.activate
  let other ← services.activate
  let quiet ← cachedFlushEof owner true
  let first ← (AppenderSpec.custom "middle" fun services => pure {
    append := fun _ => pure ()
    flush := do
      services.report {
        component := "middle"
        operation := .flush
        message := toString IO.Error.unexpectedEof
      }
      throw IO.Error.unexpectedEof
  }).start other
  let .error .unexpectedEof ← first.close.toBaseIO | fail "missing explicitly reported EOF"
  expectEq (← reports.get) #["middle"] "original flush reported its EOF"
  let bare : StartedAppender := { name := "bare", append := fun _ => pure () }
  let cleanup := { bare with close := first.flush }
  -- The escaping cleanup replays the original report without issuing another.
  let direct := other.withFailureReporting #[] "middle" .flush (cleanup.closeAfter #[])
  let .error .unexpectedEof ← direct.toBaseIO | fail "lost the escaping cleanup EOF"
  expectEq (← reports.swap #[]) #["middle"] "direct cleanup reported the same failure twice"

  -- A cached report follows the first error only when it belongs to that
  -- error, even if the other write fails with the same rendered message.
  let batch := #[event "a", event "b"]
  let checkWrites (label : String) (a b : IO Unit) (userError : Bool) := do
    let writes := { bare with append := fun logged => if logged.message == "a" then a else b }
    for (path, close) in [("bare", writes.closeAfter batch),
        ("guarded", other.closeAfterFor writes batch), ("parallel", owner.closeAfterFor writes batch)] do
      let observed := other.withFailureReporting #[] "middle" .flush close
      match ← observed.toBaseIO with
      | .error .unexpectedEof => expect (!userError) s!"{path} replaced the first user error"
      | .error (.userError "end of file") => expect userError s!"{path} replaced the first EOF"
      | _ => fail s!"{path} lost the first write failure"
      expectEq (← reports.swap #[]) (if userError then #["middle"] else #[]) s!"{path} {label}"
  checkWrites "different errors" (fail "end of file") first.flush true
  checkWrites "matching errors" (throw IO.Error.unexpectedEof) first.flush false
  checkWrites "retained first report" first.flush (fail "end of file") false

  -- Only the second write connects the owners. Its identically rendered
  -- error cannot give the first write's explicit report to the other owner.
  do
    let primary ← IO.mkRef (#[] : Array Diagnostic)
    let owner := { owner with diagnostic := fun d => primary.modify (·.push d) }
    let writes := { bare with append := fun logged =>
      if logged.message == "a" then first.flush
      else owner.withForwardedSuppression (bare.withDiagnosticGuards other) (fail "end of file") }
    let observed := other.withFailureReporting #[] "middle" .flush <|
      owner.withFailureReporting #[] "middle" .flush (owner.closeAfterFor writes batch)
    let .error .unexpectedEof ← observed.toBaseIO | fail "reconnected writes lost the first EOF"
    expectEq (← primary.get)
      #[{ component := "middle", operation := .flush, message := toString IO.Error.unexpectedEof }]
      "a later connection transferred the cached EOF report"
    expectEq (← reports.get) #[] "the reporting owner repeated its cached EOF report"

  -- A newer EOF on the auxiliary tree supersedes the entire discarded batch.
  let writes := { bare with append := fun _ => first.flush }
  let replay := do
    discard (writes.closeAfter #[event "a", event "b"]).toBaseIO
    quiet.flush
  let result ← owner.withFailureReporting #[] "outer" .flush <|
    other.attemptObserved #[] replay (some ("middle", .flush))
  let some (.unexpectedEof, suppressed) := result | fail "lost the newer EOF"
  expectEq (← reports.swap #[]) #["middle"] "discarded batch silenced a newer EOF"
  expectEq suppressed false "discarded batch deduplicated a newer EOF"

  -- An inner observer consumes the replay. The primary error renders identically.
  let observed : IO Unit := other.withFailureReporting #[] "middle" .flush do
    try
      fail "end of file"
    finally
      other.withFailureReporting #[] "inner" .close do
        discard (cleanup.closeAfter #[]).toBaseIO
  let .error (.userError "end of file") ← observed.toBaseIO | fail "lost the primary user error"
  expectEq (← reports.swap #[]) #["middle"] "discarded cleanup silenced the outer observer"

  -- Check each boundary separately. Even a matching EOF stops at the inner
  -- observer, and an unshielded EOF cannot match a different error constructor.
  let discardCleanup := discard (cleanup.closeAfter #[]).toBaseIO
  let sameError : IO Unit := other.withFailureReporting #[] "middle" .flush do
    try throw IO.Error.unexpectedEof
    finally other.withFailureReporting #[] "inner" .close discardCleanup
  let .error .unexpectedEof ← sameError.toBaseIO | fail "lost the primary EOF"
  expectEq (← reports.swap #[]) #["middle"] "cached report bypassed the inner observer"
  let unshielded : IO Unit := other.withFailureReporting #[] "middle" .flush do
    try fail "end of file" finally discardCleanup
  let .error (.userError "end of file") ← unshielded.toBaseIO | fail "cleanup replaced the user error"
  expectEq (← reports.swap #[]) #["middle"] "cached report matched by rendered message"
  expectNoLinks "cached explicit report retained a view"

private def testFreshGuardedRejection : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let services : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.component) }
  let owner ← services.activate
  let other ← services.activate
  let bare : StartedAppender := { name := "bare", append := fun _ => pure () }
  let closed ← (AppenderSpec.custom "closed" fun _ => pure { append := bare.append }).start other
  closed.close
  let write := closed.append (event "late")
  let .error e ← write.toBaseIO | fail "serialized appender admitted a late write"
  let sequential := { bare with close := do
    discard (owner.rethrowObserved (e, true) : IO Unit).toBaseIO
    write }
  let observed := owner.withFailureReporting #[] "outer" .close (other.closeAfterFor sequential #[])
  expectError observed (toString e) "fresh serialized admission rejection"
  expectEq (← reports.get) #["outer"] "fresh rejection retained a discarded auxiliary replay"
  expectNoLinks "fresh serialized rejection retained a view"

private def testBareCloseSupersedesReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let quiet ← cachedFlushEof owner true
  let loud ← cachedFlushEof owner false
  let bare : StartedAppender := {
    name := "bare"
    append := fun logged => if logged.message == "first" then loud.flush else fail "independent"
  }
  let batch := #[event "first", event "later"]
  let check (close : IO Unit) := do
    let observed := owner.withFailureReporting #[] bare.name .close do
      discard <| quiet.flush.toBaseIO
      close
    let .error .unexpectedEof ← observed.toBaseIO | fail "lost the first bare failure"
    expectEq (← reports.swap #[])
      #[{ component := bare.name, operation := .close, message := toString IO.Error.unexpectedEof }]
      "a reportable bare failure left a stale suppressed EOF"
  check (bare.closeAfter batch)
  check ({ bare with append := fun _ => throw IO.Error.unexpectedEof }.closeAfter batch)

  let other ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let first ← cachedFlushEof other true
  -- The independent middle observer must not restore the owner's stale decision.
  let replay := do
    discard quiet.flush.toBaseIO
    first.flush
  let atomic := bare.withTerminalBatch fun _ => replay
  let sequential := { bare with close := replay }
  let writing := { bare with append := fun _ => replay }
  for (label, action) in [
      ("guarded atomic", (atomic.withDiagnosticGuards other).closeAfter #[]),
      ("forwarded atomic", other.closeAfterFor atomic #[]),
      ("bare atomic", atomic.closeAfter #[]),
      ("forwarded sequential", other.closeAfterFor sequential #[]),
      ("guarded sequential", (sequential.withDiagnosticGuards other).closeAfter #[]),
      ("bare sequential", sequential.closeAfter #[]),
      ("forwarded write", other.closeAfterFor writing #[event "terminal"])] do
    -- A separate cleanup observer consumes the loud EOF. Without it the
    -- same error supersedes the middle observer's quiet replay as well.
    for shielded in [true, false] do
      let cleanup := discard loud.flush.toBaseIO
      let observed := owner.withFailureReporting #[] "outer" .flush <|
        other.withFailureReporting #[] "middle" .flush do
          try action
          finally
            if shielded then owner.withFailureReporting #[] "cleanup" .flush cleanup
            else cleanup
      let .error .unexpectedEof ← observed.toBaseIO | fail s!"{label} replay lost the EOF"
      let expected := if shielded then #["outer"] else #["middle", "outer"]
      expectEq ((← reports.swap #[]).map (·.component)) expected
        s!"independent {label} replay with shielded cleanup={shielded}"
    expectNoLinks s!"independent {label} replay retained a link"

  -- Even the first replay of a cached result may be delayed until after
  -- the independent owner refreshed its decision.
  let third ← ({} : RuntimeServices).activate
  for services in [other, third] do
    let serializer ← (AppenderSpec.custom "independent" fun _ => pure {
      append := fun _ => pure ()
      close := replay }).start services
    let observed := owner.withFailureReporting #[] "outer" .flush <|
      other.withFailureReporting #[] "middle" .flush do
        discard serializer.close.toBaseIO
        discard loud.flush.toBaseIO
        serializer.flush
    let .error .unexpectedEof ← observed.toBaseIO | fail "independent serializer lost the EOF"
    expectEq ((← reports.swap #[]).map (·.component)) #["outer"] "independent cached replay"
    expectNoLinks "independent cached replay retained a link"

  -- Only the other observer suppressed both steps. Its rethrow must not
  -- reinstate suppression for the owner, which shared just the second step.
  let shared := quiet.withDiagnosticGuards other
  let mixed := { bare with
    append := fun logged => if logged.message == "first" then first.flush else shared.flush }
  check ((mixed.withDiagnosticGuards other).closeAfter batch)
  check (other.withFailureReporting #[] "other" .close (mixed.closeAfter batch))
  check (other.withFailureReporting #[] "other" .close do
    discard <| shared.flush.toBaseIO
    mixed.closeAfter batch)
  expectNoLinks "mixed bare close retained a replay link"

  let checkInner (label : String) (outer inner : RuntimeServices) (primary : StartedAppender)
      (close : IO Unit) (propagate : Bool) (expected : Array String)
      (appenders : Array StartedAppender := #[]) := do
    let observed := outer.withFailureReporting appenders "outer" .flush do
      try
        primary.flush
      finally
        inner.withFailureReporting #[] "inner" .close do
          if propagate then return ← close
          let .error .unexpectedEof ← close.toBaseIO | fail s!"{label} lost the cleanup EOF"
    let .error .unexpectedEof ← observed.toBaseIO | fail s!"{label} lost the outer EOF"
    expectEq ((← reports.swap #[]).map (·.component)) expected
      s!"{label} cleanup reports with inner propagation={propagate}"
  let discardInner (inner : RuntimeServices) (close : IO Unit) (outer : Array StartedAppender := #[]) :=
    checkInner "discarded" owner inner quiet close false #[] outer
  discardInner owner (bare.closeAfter batch)
  -- The fallback can see the owner through the wrapper, but the owner
  -- cannot see the fallback. Only a rethrow should replace the primary EOF.
  let fallback : RuntimeServices := { diagnostic := owner.diagnostic }
  let loudCleanup := (loud.withDiagnosticGuards fallback).flush
  let quietCleanup := (quiet.withDiagnosticGuards fallback).flush
  discardInner fallback loudCleanup
  checkInner "quiet fallback" owner fallback loud quietCleanup false #["outer"]
  checkInner "loud fallback" owner fallback quiet loudCleanup true #["inner", "outer"]
  checkInner "quiet fallback" owner fallback loud quietCleanup true #[]
  -- The inner fallback shields a mixed observer without receiving the
  -- owner's replay itself. Both fallbacks can report, but the owner stays quiet.
  let observed := fallback.withFailureReporting #[] "ambient" .flush <|
    owner.withFailureReporting #[bare.withDiagnosticGuards fallback] "outer" .flush <|
      fallback.withFailureReporting #[] "inner" .flush quiet.flush
  let .error .unexpectedEof ← observed.toBaseIO | fail "fallback shield lost the flush EOF"
  expectEq ((← reports.swap #[]).map (·.component)) #["inner", "ambient"]
    "fallback shield without its own replay"
  -- Only the first replay reaches the fallback probe. Its rethrow must
  -- carry the owner's later decision without changing its own.
  for (first, last, expected, twoObservers, threeObservers) in
      [(loud, quiet, #["inner"], #["middle"], #["middle"]),
       (quiet, loud, #["outer"], #["outer"], #["inner", "outer"])] do
    let replay := do
      discard (first.withDiagnosticGuards fallback).flush.toBaseIO
      last.flush
    let split := { bare with flush := replay }
    let split := (split.withDiagnosticGuards owner).withDiagnosticGuards fallback
    checkInner "different decisions" owner fallback first split.flush true expected
    fallback.withFailureReporting #[] "ambient" .flush <|
      checkInner "three observers" owner fallback first split.flush true expected
    -- Without an inner reporting owner, the callback must refresh the fallback's history.
    let atomic := bare.withTerminalBatch fun _ => replay
    let guarded := atomic.withDiagnosticGuards owner
    let checkTwo (action : IO Unit) (expected : Array String) (label : String) := do
      let observed := owner.withFailureReporting #[] "outer" .flush <|
        fallback.withFailureReporting #[] "middle" .flush action
      let .error .unexpectedEof ← observed.toBaseIO | fail s!"{label} lost the two-observer EOF"
      expectEq ((← reports.swap #[]).map (·.component)) expected label
    let atomics := [("bare", atomic), ("owner-only", guarded),
      ("fallback", atomic.withDiagnosticGuards fallback),
      ("independently guarded", atomic.withDiagnosticGuards other)]
    for (label, child) in atomics do
      checkTwo (child.closeAfter #[]) twoObservers s!"{label} atomic replay"
    -- The owner hook starts after the last replay and ends before the fallback rethrows.
    let start ← Gate.new
    let hook ← Gate.new
    let reporting := { owner with diagnostic := fun _ => hook.enter }
    let task ← IO.asTask (start.enter *> reporting.report {
      component := "owner", operation := .flush, message := "overlap"
    }) .dedicated
    let claimed := bare.withTerminalBatch fun _ => do
      try replay finally start.release *> hook.waitEntered
    let close := do
      try (claimed.withDiagnosticGuards owner).closeAfter #[]
      finally
        start.release
        hook.release
        waitTask task
    checkTwo close (twoObservers.filter (· != "outer")) "two-observer replay with owner claim"
    -- The inner owner sees the last EOF. The middle fallback keeps the first.
    let sequential := { bare with close := replay }
    let actions := atomics.map fun (label, child) => (s!"{label} atomic", child.closeAfter #[])
    for (label, action) in ("flush", split.flush) :: ("bare sequential", sequential.closeAfter #[]) :: actions do
      let observed := owner.withFailureReporting #[] "outer" .flush <|
        fallback.withFailureReporting #[] "middle" .flush <|
          owner.withFailureReporting #[] "inner" .flush action
      let .error .unexpectedEof ← observed.toBaseIO | fail s!"{label} lost the nested EOF"
      expectEq ((← reports.swap #[]).map (·.component)) threeObservers s!"{label} nested owner replay"
  owner.withForwardedSuppression shared (discardInner other (bare.closeAfter batch))
  let viewed := { bare with append := fun _ => (loud.withDiagnosticGuards other).flush }
  discardInner other (viewed.closeAfter batch)
  let peer ← ({ diagnostic := owner.diagnostic } : RuntimeServices).activate
  peer.withFailureReporting #[] "independent" .close (discardInner other (viewed.closeAfter batch))
  owner.withForwardedSuppression (bare.withDiagnosticGuards peer) do
    discardInner peer ((mixed.withDiagnosticGuards other).closeAfter batch)
    discardInner peer ((mixed.withDiagnosticGuards other).closeAfter batch) #[quiet]
  expectNoLinks "discarded partial replay retained a link"

  -- Only other suppressed both writes. While linked, the inner observer
  -- shields the primary EOF until it propagates the mixed failure.
  let some failure ← Internal.attemptWithDisposition other #[]
      ((mixed.withDiagnosticGuards other).closeAfter batch)
    | fail "missing mixed terminal failure"
  let cleanup := { bare with close := failure.rethrow other }
  let otherLoud ← cachedFlushEof other false
  let guarded := cleanup.withDiagnosticGuards other
  let checkLinked (label : String) (close : IO Unit) := do
    checkInner label owner other quiet close false #[]
    checkInner label owner other quiet close true #["outer"]
    checkInner label other owner otherLoud close false #["outer"]
    checkInner label other owner otherLoud close true #["inner"]
  let some reportable ← Internal.attemptWithDisposition owner #[] cleanup.close
    | fail "missing reportable partial replay"
  owner.withForwardedSuppression shared do
    checkLinked "bare" (cleanup.closeAfter #[])
    checkLinked "guarded" guarded.close
    checkLinked "guarded sequential" (guarded.closeAfter #[])
    checkLinked "live partial" (reportable.rethrow owner)
    -- The peer connects only through other, the sole common participant.
    -- Its report must preserve both participants' decisions on rethrow.
    other.withForwardedSuppression (bare.withDiagnosticGuards peer) do
      for (outer, expected) in [(other, true), (owner, false)] do
        let some (.unexpectedEof, suppressed) ← outer.attemptObserved #[] <|
            peer.withFailureReporting #[] "peer" .close (reportable.rethrow owner)
          | fail "linked peer lost the mixed EOF"
        expectEq suppressed expected "linked peer changed the outer suppression decision"
        expectEq ((← reports.swap #[]).map (·.component)) #["peer"] "linked peer reports once"
      discardInner peer (reportable.rethrow owner)
      checkInner "linked peer" other peer otherLoud (reportable.rethrow owner) false #["outer"]
  -- The parallel probes must retain both decisions when the link ends
  -- before the inner observer rethrows.
  checkLinked "temporary link" (owner.withForwardedSuppression shared guarded.close)
  -- A disconnected reporting observer shields its caller just like a linked one.
  for close in [cleanup.closeAfter #[], guarded.close] do
    checkLinked "unlinked" close
  expectNoLinks "mixed cleanup retained a view"

  -- A reporting observer inside the atomic callback shields its parallel
  -- probes until the cleanup EOF actually escapes that observer.
  for propagate in [false, true] do
    let atomic := (bare.withDiagnosticGuards owner).withTerminalBatch fun _ => do
      try
        quiet.flush
      finally
        owner.withFailureReporting #[] "inner" .close do
          if propagate then return ← loud.flush
          let .error .unexpectedEof ← loud.flush.toBaseIO | fail "lost the atomic cleanup EOF"
    let observed := owner.withFailureReporting #[] "outer" .close (atomic.closeAfter #[])
    let .error .unexpectedEof ← observed.toBaseIO | fail "lost the atomic callback EOF"
    expectEq ((← reports.swap #[]).map (·.component)) (if propagate then #["inner", "outer"] else #[])
      s!"atomic cleanup reports with inner propagation={propagate}"
    expectNoLinks "atomic callback retained a view"

  let calls ← IO.mkRef 0
  let discardFailure : IO Unit := do
    calls.modify (· + 1)
    discard loud.flush.toBaseIO
  let checkCleanup (label : String) (cleanup : IO Unit) := do
    let observed := owner.withFailureReporting #[] "outer" .flush do
      try
        quiet.flush
      finally
        cleanup
    let .error .unexpectedEof ← observed.toBaseIO | fail s!"{label} lost the primary EOF"
    expectEq (← calls.swap 0) 1 s!"{label} ran cleanup once"
    expectEq (← reports.swap #[]) #[] s!"{label} overwrote the primary suppressed EOF"
    expectNoLinks s!"{label} retained a view"
  checkCleanup "empty cleanup" ({ bare with close := discardFailure }.closeAfter #[])
  let filtered := bare.withFilter { apply := fun _ => do discardFailure; pure .deny }
  checkCleanup "filtered cleanup" (filtered.append (event "cleanup"))
  checkCleanup "bare terminal cleanup"
    ({ bare with append := fun _ => discardFailure }.appendTerminal (event "cleanup"))
  for (source, expected) in [(quiet, true), (loud, false)] do
    let throwing := bare.withFilter { apply := fun _ => source.flush *> pure .deny }
    let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[] (throwing.append (event "throw"))
      | fail "throwing bare filter lost the EOF"
    expectEq suppressed expected "throwing bare filter changed the escaping replay"
  for child in [bare, bare.withDiagnosticGuards owner, bare.withDiagnosticGuards {}] do
    let cleanup := child.withTerminalBatch fun _ => discardFailure
    checkCleanup "atomic cleanup" (cleanup.closeAfter #[])
    checkCleanup "direct atomic cleanup" (discard <| cleanup.tryCloseAfter #[])
    for (source, expected) in [(quiet, true), (loud, false)] do
      let failing := child.withTerminalBatch fun _ => source.flush
      let some (.unexpectedEof, suppressed) ← owner.attemptObserved #[] (failing.closeAfter #[])
        | fail "atomic cleanup lost its failure"
      expectEq suppressed expected "atomic cleanup propagated the wrong disposition"

  let spec := AppenderSpec.custom "cleanup" fun _ => pure {
    append := fun _ => discardFailure
    flush := discardFailure
  }
  for services in [owner, other] do
    let cleanup ← spec.start services
    checkCleanup "open serialized flush" cleanup.flush
    checkCleanup "open serialized append" (cleanup.append (event "cleanup"))
    checkCleanup "serialized close" cleanup.close

  -- A callback can discard a cached failure from a different tree.
  let callbacks := { bare with
    append := fun _ => discardFailure
    flush := discardFailure
    quiesce := discardFailure
    close := discardFailure }
  for services in [owner, other, ({} : RuntimeServices)] do
    let guarded := callbacks.withDiagnosticGuards services
    checkCleanup "guarded append" (guarded.append (event "cleanup"))
    checkCleanup "guarded flush" guarded.flush
    checkCleanup "guarded quiesce" guarded.quiesce
    checkCleanup "guarded close" guarded.close
  let nested := (callbacks.withDiagnosticGuards {}).withDiagnosticGuards owner
  checkCleanup "nested guarded append" (nested.append (event "cleanup"))
  checkCleanup "nested guarded flush" nested.flush

private def testFreshBareFilterFailure : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.component) } : RuntimeServices).activate
  let bare : StartedAppender := { name := "bare", append := fun _ => fail "denied write ran" }
  let base := AppenderSpec.custom "invalid" fun _ => pure { append := bare.append }
  let bad := base.async { capacity := 0 }
  let .error e ← (bad.start owner).toBaseIO | fail "invalid async capacity was accepted"
  let filtered := bare.withFilter { apply := fun _ => do
    discard (bad.start owner)
    pure .deny }
  let observed := owner.withFailureReporting #[filtered] "outer" .append do
    discard (owner.rethrowObserved (e, true) : IO Unit).toBaseIO
    filtered.append (event "next")
  expectError observed (toString e) "fresh bare filter validation failure"
  expectEq (← reports.swap #[]) #["outer"] "fresh bare filter failure retained stale suppression"
  expectError (owner.withDiagnosticsSuppressed observed) (toString e) "suppressed bare filter failure"
  expectEq (← reports.get) #[] "fresh bare filter failure lost live suppression"
  expectNoLinks "fresh bare filter failure retained a view"

private def testBareFilterExplicitReport : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let diagnostic : Diagnostic := { component := "sink", operation := .append, message := "failed" }
  let bare : StartedAppender := {
    name := "sink"
    append := fun _ => do
      owner.report diagnostic
      fail "failed"
  }
  let filtered := bare.withFilter (.constant .neutral)
  for sink in [bare, filtered, filtered.withFilter (.constant .neutral)] do
    routeEvent owner #[sink] (event "probe")
    expectEq (← reports.swap #[]) #[diagnostic] "routed explicit append failure reported once"
    let nested (component : String) := owner.withFailureReporting #[] component .append <|
      owner.withFailureReporting #[] "sink" .append (sink.append (event "probe"))
    expectError (nested "outer") "failed" "distinct enclosing observer"
    expectEq (← reports.swap #[]) #[diagnostic, { diagnostic with component := "outer" }]
      "deduplication silenced a distinct enclosing diagnostic"
    expectError (nested "sink") "failed" "identical enclosing observer"
    expectEq (← reports.swap #[]) #[diagnostic] "identical enclosing diagnostic reported twice"
    let some (.userError "failed", false) ← owner.attemptObserved #[] (sink.append (event "probe"))
        (some ("sink", .append)) | fail "deduplication suppressed the failure"
    expectEq (← reports.swap #[]) #[diagnostic] "reporting attempt repeated an explicit diagnostic"

    -- Start a hook after the write has failed. Only the inner observer
    -- sees it live, but its suppression must reach the outer observer.
    let start ← Gate.new
    let hook ← Gate.new
    let busy := { owner with diagnostic := fun _ => hook.enter }
    let task ← IO.asTask (start.enter *> busy.report diagnostic) .dedicated
    let observed := owner.withFailureReporting #[] "outer" .append do
      try
        owner.withFailureReporting #[] "sink" .append do
          try sink.append (event "probe")
          finally start.release *> hook.waitEntered
      finally
        hook.release
        waitTask task
    expectError observed "failed" "nested observer with an overlapping hook"
    expectEq (← reports.swap #[]) #[diagnostic] "outer observer lost live hook suppression"

  -- A hook that starts after the explicit report still suppresses the
  -- failure if it holds the guard when the observer tries to report.
  let ready ← Gate.new
  let attempt := owner.attemptObserved #[] (do
    owner.report diagnostic
    ready.enter
    fail "failed") (some ("sink", .append))
  let task ← IO.asTask attempt .dedicated
  ready.waitEntered
  let busy := { owner with diagnostic := fun _ => do
    ready.release
    discard (IO.wait task) }
  try busy.report diagnostic finally ready.release
  let some (.userError "failed", true) ← waitTask task | fail "deduplication masked an active guard"
  expectEq (← reports.swap #[]) #[diagnostic] "active guard repeated an explicit diagnostic"

  -- Only the observer on the reporting tree should deduplicate the throw.
  let independent ← IO.mkRef (#[] : Array Diagnostic)
  let other ← ({ diagnostic := fun d => independent.modify (·.push d) } : RuntimeServices).activate
  let observed := owner.withFailureReporting #[] bare.name .append <|
    other.withFailureReporting #[] bare.name .append (filtered.append (event "probe"))
  expectError observed "failed" "independent filtered append"
  expectEq (← reports.swap #[]) #[diagnostic] "outer observer lost its explicit report"
  expectEq (← independent.get) #[diagnostic] "an explicit report silenced an independent owner"

  -- A successful filter must leave the enclosing observer's history alone.
  let denied := bare.withFilter { apply := fun _ => do owner.report diagnostic; pure .deny }
  let later := owner.withFailureReporting #[] bare.name .append do
    denied.append (event "denied")
    fail "failed"
  expectError later "failed" "independent failure after a successful filter"
  expectEq (← reports.get) #[diagnostic, diagnostic] "a successful filter silenced a later failure"
  expectNoLinks "explicit bare filter report retained a view"

private def testBareTerminalExplicitReports : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let independent ← IO.mkRef (#[] : Array Diagnostic)
  let other ← ({ diagnostic := fun d => independent.modify (·.push d) } : RuntimeServices).activate
  let diagnostic : Diagnostic := { component := "sink", operation := .close, message := "failed" }
  let closing : IO Unit := do
    owner.report diagnostic
    fail "failed"
  let bare : StartedAppender := { name := "sink", append := fun _ => pure () }
  let atomic := bare.withTerminalBatch fun _ => closing
  let sequential := { bare with close := closing }
  let writing := { bare with append := fun _ => closing }
  for (label, action) in [
      ("atomic", atomic.closeAfter #[]),
      ("direct atomic", discard <| atomic.tryCloseAfter #[]),
      ("sequential close", sequential.closeAfter #[]),
      ("terminal write", writing.closeAfter #[event "t"])] do
    let observe := owner.withFailureReporting #[] "sink" .close (α := Unit)
    expectError (observe action) "failed" label
    expectEq (← reports.swap #[]) #[diagnostic] s!"{label} explicit report"
    let nested := other.withFailureReporting #[] "sink" .close action
    expectError (observe nested) "failed" s!"independent {label}"
    expectEq (← reports.swap #[]) #[diagnostic] s!"{label} auxiliary report"
    expectEq (← independent.swap #[]) #[diagnostic] s!"{label} silenced an independent owner"

  -- A later failed write contributes its own report while the first error escapes.
  let later := { diagnostic with component := "later" }
  let writes := { bare with append := fun logged => do
    owner.report (if logged.message == "first" then diagnostic else later)
    fail "failed" }
  let observed := owner.withFailureReporting #[] "sink" .close <|
    owner.withFailureReporting #[] "later" .close (writes.closeAfter #[event "first", event "later"])
  expectError observed "failed" "two failed terminal writes"
  expectEq (← reports.swap #[]) #[diagnostic, later] "combined writes retain both explicit reports"

  -- A successful write's report cannot deduplicate a later close failure.
  let successful := { bare with append := fun _ => owner.report diagnostic, close := fail "failed" }
  let observed := owner.withFailureReporting #[] "sink" .close (successful.closeAfter #[event "t"])
  expectError observed "failed" "close after successful terminal write"
  expectEq (← reports.get) #[diagnostic, diagnostic] "successful write silenced a later failure"
  expectNoLinks "explicit bare shutdown report retained a view"

private def testPendingFilteredReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let services : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d.component) }
  let owner ← services.activate
  let pending ← services.activate
  let quiet ← cachedFlushEof owner true
  let loud ← cachedFlushEof owner false
  let bare : StartedAppender := { name := "bare", append := fun _ => fail "denied write ran" }
  let saved ← IO.mkRef SuppressionSnapshot.empty
  let hook := { pending with diagnostic := fun _ => do saved.set (← pending.captureSuppression bare) }
  hook.report { component := "hook", operation := .append, message := "capture" }
  let snapshot ← saved.get
  expect (!snapshot.isEmpty) "missing pending delivery hook"
  -- Install the observers inside the batch so the batch's isolation cannot
  -- hide a discarded replay from the write itself.
  let atomic := bare.withTerminalBatch fun _ => do
    let filtered := bare.withFilter { apply := fun _ => do discard loud.flush.toBaseIO; pure .deny }
    let cleanup := owner.withFailureReporting #[] "owner" .flush do
      try quiet.flush finally filtered.append (event "cleanup")
    let .error .unexpectedEof ← cleanup.toBaseIO | fail "pending cleanup lost the primary EOF"
    expectEq (← reports.swap #[]) #[] "pending filtered cleanup replaced the primary EOF"
    for (source, expected) in [(quiet, #[]), (loud, #["owner"])] do
      let throwing := bare.withFilter { apply := fun _ => source.flush *> pure .deny }
      let observed := owner.withFailureReporting #[] "owner" .append <|
        pending.withFailureReporting #[] "pending" .append (throwing.append (event "terminal"))
      let .error .unexpectedEof ← observed.toBaseIO | fail "pending filter lost the escaping EOF"
      expectEq (← reports.swap #[]) expected "pending hook and independent filter replay"
  pending.closeAfterFor atomic #[] snapshot
  expectNoLinks "pending filter retained a view"

private def callbackCore : CoreCtx IO := {
  enabled := fun _ _ => pure true
  now := pure 0
  sink := fun _ => pure ()
  close := pure ()
}

private def testExplicitReportScope : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let taps ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let base := AppenderSpec.custom "invalid" fun _ => pure { append := fun _ => pure () }
  let bad := base.async { capacity := 0 }
  let config : Loggers.LogConfig := {
    appenders := #[bad]
    services := { owner with diagnostic := fun d => taps.modify (·.push d) }
  }
  let message := toString AsyncConfigError.zeroCapacity
  let expected : Diagnostic := { component := bad.name, operation := .startup, message }
  let action : Logger [] StartedAppender := fun _ => bad.start owner
  let observed := owner.withFailureReporting #[] bad.name .startup <|
    runWith callbackCore <| Logger.tapErrorWith action fun _ => discard config.start
  let .error (.userError error) ← observed.toBaseIO | fail "lost primary startup error"
  expectEq error message "primary validation failure"
  expectEq (← taps.swap #[]) #[expected] "tap explicitly reports its own validation failure"
  expectEq (← reports.swap #[]) #[expected] "tap report cannot silence primary startup"

  let otherThread := owner.withFailureReporting #[] bad.name .startup do
    let task ← IO.asTask (discard config.start) .dedicated
    expectError (waitTask task) message "concurrent validation"
    discard <| bad.start owner
  expectError otherThread message "primary validation after concurrent report"
  expectEq (← taps.swap #[]) #[expected] "other thread explicitly reported validation"
  expectEq (← reports.swap #[]) #[expected] "other thread at the same depth cannot silence startup"

  -- A successful inner observer forwards no replay. The outer observer must
  -- still remember the explicit report made at its own depth.
  let sameScope := owner.withFailureReporting #[] bad.name .startup do
    owner.withFailureReporting #[] bad.name .startup do
      expectError (discard config.start) message "nested validation"
    discard <| bad.start owner
  expectError sameScope message "same-scope validation"
  expectEq (← taps.get) #[expected] "same-scope validation reported once"
  expectEq (← reports.get) #[] "explicit report reaches all observers at the same depth"

private def testDiscardedCallbackReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.component) } : RuntimeServices).activate
  let other ← ({} : RuntimeServices).activate
  let core := callbackCore
  for suppressed in [false, true] do
    let primary ← cachedFlushEof owner suppressed
    let secondary ← cachedFlushEof owner (!suppressed)
    let calls ← IO.mkRef 0
    let discarded : IO Unit := do
      calls.modify (· + 1)
      secondary.flush
    let check (label : String) (action : IO Unit) := do
      let observed := owner.withFailureReporting #[] label .flush action
      let .error .unexpectedEof ← observed.toBaseIO | fail s!"{label} lost the primary EOF"
      expectEq (← calls.swap 0) 1 s!"{label} executed the callback once"
      expectEq (← reports.swap #[]) (if suppressed then #[] else #[label])
        s!"{label} preserved the primary EOF disposition"
    let cleanup (label : String) (action : IO Unit) := check label do
      try
        primary.flush
      finally
        action
    for (label, source) in [("shared hook", owner), ("independent hook", other)] do
      let reporting := { source with diagnostic := fun _ => discarded }
      cleanup label <| reporting.report {
        component := "cleanup", operation := .close, message := "secondary" }
    let action : Logger [] Unit := fun _ => primary.flush
    let interpolate : IO String := discarded *> pure "unreachable"
    check "tapError!" <| runWith core do
      tapError! .error action "{← interpolate}"
    check "tapErrorWith" <| runWith core <| Logger.tapErrorWith action fun _ => liftM discarded
    cleanup "logFailure!" do
      let result ← runWith core do
        logFailure! .error (.error "original" : Except String Unit) "{← interpolate}"
      expect (result matches .error "original") "logFailure! replaced the result"
    cleanup "logFailureNamed" do
      let lifted : CoreCtx (ExceptT String IO) := {
        enabled := fun _ _ => pure true
        now := pure 0
        sink := fun _ => ExceptT.lift discarded
        close := pure ()
      }
      let result ← ExceptT.run <| runWith lifted <|
        logFailureNamed provenance% .error (.error "original" : Except String Unit)
          (Thunk.mk fun _ => EventFields.empty) (Thunk.mk fun _ => "failed")
      expect (result matches .ok (.error "original")) "logFailureNamed replaced the result"

    -- A nested observer must still see replays originating inside the callback.
    let nested ← IO.mkRef none
    check "nested tap" <| runWith core <| Logger.tapErrorWith action fun _ => do
      let failure? ← owner.attemptObserved #[] discarded
      nested.set (failure?.map Prod.snd)
    expectEq (← nested.get) (some (!suppressed)) "nested observer saw the callback's disposition"

    -- The tree discarding the error may be unrelated to both cached failures.
    let child : StartedAppender := { name := "other", append := fun _ => discarded }
    cleanup "route" (routeEvent other #[child] (event "failure"))
    let suppressor ← DuplicateSuppressor.start child other
    try
      cleanup "duplicate suppressor" (suppressor.append (event "failure"))
    finally
      suppressor.close
    check "decorator cleanup" <|
      other.withStartupCleanup { child with close := discarded } fun _ => primary.flush
    let spec := AppenderSpec.custom "cleanup" fun _ => pure {
      append := fun _ => pure ()
      close := discarded
    }
    let config : Loggers.LogConfig := { appenders := #[spec], services := other }
    let broken := AppenderSpec.custom "broken" fun _ => primary.flush *> fail "unreachable"
    check "startup rollback" <| discard { config with appenders := #[spec, broken] }.start
    check "run cleanup" <| Loggers.run config fun _ => primary.flush

private def testRunCleanupReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let eof := toString IO.Error.unexpectedEof
  for suppressShutdown in [true, false] do
    let application ← cachedFlushEof owner (!suppressShutdown)
    let shutdown ← cachedFlushEof owner suppressShutdown
    let closes ← IO.mkRef 0
    let spec := AppenderSpec.custom "shutdown" fun _ => pure {
      append := fun _ => pure ()
      close := do
        closes.modify (· + 1)
        shutdown.flush
    }
    let config : Loggers.LogConfig := { appenders := #[spec], services := owner }
    let action : Logger [] Unit := fun _ => application.flush
    let observed := owner.withFailureReporting #[] "application" .flush (Loggers.run config action)
    let .error .unexpectedEof ← observed.toBaseIO | fail "lost the primary application EOF"
    expectEq (← closes.get) 1 "shutdown replayed its own cached EOF"
    let expected : Array Diagnostic := if suppressShutdown then
        #[{ component := "application", operation := .flush, message := eof }]
      else
        #[{ component := spec.name, operation := .close, message := eof },
          { component := "runtime", operation := .close,
            message := s!"shutdown also failed while preserving the application error: {eof}" }]
    expectEq (← reports.swap #[]) expected "cleanup preserves the application's replay disposition"

private def testDirectFallbackFailure : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let fallback : RuntimeServices := {}
  let raw : StartedAppender := {
    name := "raw"
    append := fun _ => pure ()
    flush := fail "raw flush"
    close := fail "raw close"
  }
  let guarded (child : StartedAppender) := (child.withDiagnosticGuards owner).withDiagnosticGuards fallback
  let fb := guarded { raw with quiesce := do
    expect (!(← owner.diagnosticsSuppressed)) "fallback suppression reached the owner"
    expect (!(← Internal.diagnosticViewsEmpty)) "the fallback view was not registered" }
  let ord := { raw with close := fail "ordinary close" }.withDiagnosticGuards owner
  let observe := owner.withFailureReporting #[] "owner" .close
  let checkSibling (quiesce : IO Unit) := do
    expectError (observe (quiesce *> ord.close)) "ordinary close" "ordinary sibling"
    expectEq (← reports.swap #[])
      #[{ component := "owner", operation := .close, message := "ordinary close" }]
      "successful quiescence suppressed an ordinary close"
    expectNoLinks "ordinary close retained its sibling's view"
  checkSibling (guarded { raw with quiesce := fallback.withDiagnosticsSuppressed (pure ()) }).quiesce
  fallback.withDiagnosticsSuppressed do
    checkSibling fb.quiesce
    let failing := guarded { raw with quiesce := fail "raw quiesce" }
    expectError (observe failing.quiesce) "raw quiesce" "raw fallback quiescence"
    expectError (observe fb.flush) "raw flush" "raw fallback flush"
    expectError (observe fb.close) "raw close" "raw fallback close"
    expectEq (← reports.get) #[] "a failing fallback call lost its suppression"
  expectNoLinks "direct fallback calls retained a view"

private def testRuntimeLifecycleSuppression : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let fallback : RuntimeServices := {}
  let check (flush useFallback : Bool) := do
    let gate ← Gate.new
    let spec (name : String) (action : IO Unit) :=
      let base := AppenderSpec.custom name fun _ => pure {
        append := fun _ => pure ()
        close := if flush then pure () else action
      }
      if flush then base.mapStarted fun _ child => pure { child with flush := action }
      else base
    let first := spec "first" (throw IO.Error.unexpectedEof)
    let first := if useFallback then
        first.mapStarted fun _ child => pure (child.withDiagnosticGuards fallback)
      else first
    let second := spec "second" do
      gate.enter
      if useFallback then
        expect (!(← owner.diagnosticsSuppressed)) "runtime linked the fallback to an unrelated appender"
    -- Flush visits declaration order, close visits reverse order.
    let appenders := if flush then #[second, first] else #[first, second]
    let runtime ← ({ appenders, services := owner } : Loggers.LogConfig).start
    let action := if flush then runtime.flush else runtime.close
    let guard := if useFallback then fallback else owner
    let .error .unexpectedEof ← (releaseAfterSuppression guard gate action).toBaseIO
      | fail "lost the later appender's EOF"
    expectEq (← reports.get) #[]
      s!"runtime lost explicit suppression between appenders (flush={flush}, fallback={useFallback})"
    expect (!(← guard.diagnosticsSuppressed)) "runtime retained suppression after the operation"
    if flush then runtime.close
    else
      let some (.unexpectedEof, true) ← owner.attemptObserved #[] runtime.close
        | fail "runtime lost the suppressed close disposition"
      for replay in [runtime.close, runtime.flush] do
        let some (.unexpectedEof, suppressed) ← fallback.attemptObserved #[] replay
          | fail "runtime lost the cached close EOF"
        expectEq suppressed useFallback "only the failing appender contributes its fallback"
  for flush in [false, true] do
    check flush false
    check flush true

  let guarded (spec : AppenderSpec) :=
    spec.mapStarted fun _ child => pure (child.withDiagnosticGuards fallback)
  let base := AppenderSpec.custom "fallback" fun _ => pure { append := fun _ => pure () }
  let cached ← cachedFlushEof owner true
  let quiet (name : String) := AppenderSpec.custom name fun _ => pure {
    append := fun _ => pure ()
    flush := cached.flush
  }
  -- No active claim can mask a missing replay. A successful sibling contributes
  -- no guards, and two suppressed failures share only their common guards.
  let first := guarded (quiet "first")
  let second := quiet "second"
  for (appenders, expected) in [(#[first], true), (#[guarded base, second], false),
      (#[first, second], false)] do
    let runtime ← ({ appenders, services := owner } : Loggers.LogConfig).start
    for action in [runtime.flush, runtime.close, runtime.flush, runtime.close] do
      let some (.unexpectedEof, suppressed) ← fallback.attemptObserved #[] action
        | fail "runtime lost the first lifecycle error"
      expectEq suppressed expected "fallback participation in initial and cached failures"
      expectNoLinks "runtime lifecycle retained a fallback view"
  expectEq (← reports.get) #[] "cached suppressed failures reported during runtime cleanup"

  let seed (action : IO Unit) : IO Unit := do
    discard <| (fallback.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
    action
  let mixed ← ({ appenders := #[first, second], services := owner } : Loggers.LogConfig).start
  for action in [mixed.flush, mixed.close, mixed.flush, mixed.close] do
    let some (.unexpectedEof, false) ← fallback.attemptObserved #[] (seed action)
      | fail "partial runtime participant retained a stale suppressed EOF"
    expectNoLinks "mixed runtime failure retained a link"
  -- Neither nesting order may hide the other participant's decision.
  let partialObserver := { fallback with diagnostic := fun d => reports.modify (·.push d) }
  let some (.unexpectedEof, true) ← owner.attemptObserved #[] <|
      partialObserver.withFailureReporting #[] "partial" .close (seed mixed.close)
    | fail "inner partial observer replaced the common participant's decision"
  expectEq ((← reports.swap #[]).map (·.component)) #["partial"] "inner partial participant"
  let some (.unexpectedEof, false) ← fallback.attemptObserved #[] <| seed <|
      owner.withFailureReporting #[] "common" .close mixed.close
    | fail "inner common observer left the outer partial participant suppressed"
  expectEq (← reports.get) #[] "inner common participant reported a suppressed failure"

  let ordinary := AppenderSpec.custom "ordinary" fun _ => pure {
    append := fun _ => pure ()
    close := fail "ordinary close failed"
  }
  let config : Loggers.LogConfig := { appenders := #[guarded base, ordinary], services := owner }
  let action : Logger [] Unit := fun _ => fail "application failed"
  let .error (.userError "application failed") ←
      (fallback.withDiagnosticsSuppressed (Loggers.run config action)).toBaseIO
    | fail "shutdown replaced the application error"
  let expected : Diagnostic := {
    component := ordinary.name, operation := .close, message := "ordinary close failed" }
  expectEq (← reports.swap #[]) #[expected,
    { component := "runtime", operation := .close,
      message := "shutdown also failed while preserving the application error: ordinary close failed" }]
    "a sibling's fallback suppressed a shutdown diagnostic"
  expectNoLinks "run cleanup retained a link"

  -- Close visits first, second, then the reportable failure. It must supersede
  -- an earlier EOF even on the fallback that participated only in the first step.
  let runtime ← { config with appenders := #[ordinary, second, first] }.start
  for action in [runtime.close, runtime.flush] do
    let some (.unexpectedEof, false) ← fallback.attemptObserved #[] (seed action)
      | fail "reportable runtime failure lost an earlier participant"
    expectNoLinks "reportable runtime failure retained a view"
  expectEq (← reports.get) #[expected] "only the ordinary appender reports its close failure"

private def testRuntimeSuppressedReplay : IO Unit := do
  let reports ← IO.mkRef (#[] : Array String)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d.message) } : RuntimeServices).activate
  let closing ← Gate.new
  let base := AppenderSpec.custom "runtime-replay" fun _ => pure {
    append := fun _ => pure ()
    close := closing.enter
  }
  let spec := base.mapStarted fun _ child => pure { child with
    quiesce := owner.withDiagnosticsSuppressed (fail "suppressed quiescence") }
  let runtime ← ({ appenders := #[spec.async], services := owner } : Loggers.LogConfig).start
  let replay (operation : DiagnosticOperation) (action : IO Unit) :=
    expectError (owner.withFailureReporting #[] "runtime" operation action)
      "suppressed quiescence" "runtime replay"
  let first ← IO.asTask runtime.close .dedicated
  closing.waitEntered
  -- Start waiters after the live suppression scope has ended.
  let waiter (operation : DiagnosticOperation) (action : IO Unit) := do
    let ready ← IO.Promise.new
    let task ← IO.asTask (replay operation (ready.resolve () *> action)) .dedicated
    discard <| IO.wait ready.result?
    pure task
  let flush ← waiter .flush runtime.flush
  let close ← waiter .close runtime.close
  closing.release
  expectError (waitTask first) "suppressed quiescence" "initial runtime close"
  waitTask flush
  waitTask close
  expectEq (← reports.get) #[] "runtime waiters retained suppression"
  replay .flush runtime.flush
  replay .close runtime.close
  expectEq (← reports.get) #[] "closed runtime retained suppression"

private def testOverlappingReplays : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let services : RuntimeServices := { diagnostic := fun d => reports.modify (·.push d) }
  let a ← services.activate
  let b ← services.activate
  let c ← ({} : RuntimeServices).activate
  let relay ← ({} : RuntimeServices).activate
  let bare : StartedAppender := { name := "bare", append := fun _ => pure () }
  let child := bare.withDiagnosticGuards c
  let older ← a.activateFor (child.withDiagnosticGuards b)
  let newer ← a.activateFor child
  let unrelated : Diagnostic := { component := "unrelated", operation := .append, message := "unrelated" }
  let paths (action : IO Unit) (forwarder := a) := [
    ("forwarded", forwarder.withForwardedSuppression bare action),
    ("bare atomic", (bare.withTerminalBatch fun _ => action).closeAfter #[]),
    ("bare sequential", { bare with close := action }.closeAfter #[])]
  let checkReport (label : String) (failure : Internal.LifecycleFailure) := do
    expectEq (← reports.swap #[]) #[unrelated] s!"{label} original report"
    -- Make the EOF reportable so suppression cannot mask a lost report.
    let reportable := failure.combine (.ofError .unexpectedEof)
    for (observer, expected) in [(b, #[]), (a, #[unrelated])] do
      let some (.unexpectedEof, false) ← observer.attemptObserved #[] (reportable.rethrow b)
          (some (unrelated.component, unrelated.operation)) (fun _ => unrelated.message)
        | fail s!"{label} lost the reportable EOF"
      expectEq (← reports.swap #[]) expected s!"{label} only b owns the live report"
  let check (previous : RuntimeServices) (quiet expectedB : Bool)
      (report := false) (viaRelay := false) := do
    let checkFailure (label : String) (failure : Internal.LifecycleFailure) := do
      for (name, observer, expected) in [("c", c, !quiet), ("b", b, expectedB), ("a", a, !quiet)] do
        let some (.unexpectedEof, suppressed) ← observer.attemptObserved #[] (failure.rethrow b)
          | fail s!"{label} lost the EOF for {name}"
        expectEq suppressed expected s!"{label} decision for {name} (relay={viaRelay})"
      if report then checkReport label failure
    let action : IO Unit := do
      if report then b.report unrelated
      let replay : IO Unit := previous.rethrowObserved (.unexpectedEof, quiet)
      let replay := if viaRelay then relay.withFailureReporting #[] "relay" .flush replay else replay
      discard replay.toBaseIO
      newer.rethrowObserved (.unexpectedEof, !quiet)
    for (path, step) in paths action do
      -- With an enclosing probe for a, only c's newer decision is carried.
      let capture := Internal.attemptWithDisposition b #[] step
      for (label, attempt) in [("one probe", capture),
          ("multiple probes", a.withFailureReporting #[] "outer" .close capture)] do
        let some failure ← attempt | fail s!"{path} lost the overlapping EOF"
        checkFailure s!"{path} ({label})" failure
    if report then
      -- Only the auxiliary probe sees b's report when c captures directly.
      for report? in [none, some ("capture", .close)] do
        let some failure ← b.withFailureReporting #[] "outer" .close <|
            Internal.attemptWithDisposition c #[] action report?
          | fail "lost the recaptured EOF"
        checkFailure s!"direct capture (report={report?.isSome})" failure
  for quiet in [true, false] do
    check older quiet quiet
  for viaRelay in [false, true] do
    for quiet in [true, false] do
      check older quiet quiet (report := true) (viaRelay := viaRelay)
    -- A discarded replay on b alone shares no guards with the escaping EOF, even through relay.
    check b (quiet := true) (expectedB := false) (report := true) (viaRelay := viaRelay)
  -- A live report inside the forwarder belongs to b, but makes no new decision
  -- for b, even if the forwarder also discarded a disjoint replay.
  for disjoint in [false, true] do
    let some failure ← b.withFailureReporting #[] "outer" .close <|
        Internal.attemptWithDisposition c #[] (do
          discard (older.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
          a.withForwardedSuppression bare do
            if disjoint then discard (b.rethrowObserved (.unexpectedEof, false) : IO Unit).toBaseIO
            b.report unrelated
            newer.rethrowObserved (.unexpectedEof, false))
      | fail "lost the EOF with a live auxiliary report"
    let some (.unexpectedEof, true) ← b.attemptObserved #[] (failure.rethrow c)
      | fail s!"live report erased b's historical suppression (disjoint={disjoint})"
    checkReport s!"forwarded live report (disjoint={disjoint})" failure
  let checkProjected (label : String) (previous : IO Unit) (expectedB : Bool) := do
    let some failure ← b.withFailureReporting #[] "outer" .close <|
        Internal.attemptWithDisposition c #[] (do
          b.report unrelated
          discard previous.toBaseIO
          c.rethrowObserved (.unexpectedEof, false))
      | fail s!"{label} lost the forwarded EOF"
    for (name, observer, expected) in [("b", b, expectedB), ("a", a, false), ("c", c, false)] do
      let some (.unexpectedEof, suppressed) ← observer.attemptObserved #[] (failure.rethrow c)
        | fail s!"{label} lost the EOF for {name}"
      expectEq suppressed expected s!"{label} decision for {name}"
    checkReport label failure
  let checkNested (path : String) (step : IO Unit) (expectedB : Bool) := do
    for (route, previous) in [("direct", step),
        ("relay", relay.withFailureReporting #[] "relay" .flush step)] do
      checkProjected s!"nested {path} ({route}, overlap={expectedB})" previous expectedB
  -- When a supersedes the joint EOF, b and c retain only their own decisions.
  -- The later EOF on c overlaps b only if b participated in the forwarded EOF.
  for (initial, expectedB) in [(older, true), (b, false)] do
    let action : IO Unit := do
      discard (initial.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
      a.rethrowObserved (.unexpectedEof, false)
    for (path, step) in paths action do
      checkNested path step expectedB
  -- b participates with a, but c appeared only in a disjoint discarded EOF.
  -- Including c in the forwarded participants would incorrectly preserve b.
  let ab ← a.activateFor (bare.withDiagnosticGuards b)
  let withoutC : IO Unit := a.withForwardedSuppression bare do
    discard (c.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
    discard (ab.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
    a.rethrowObserved (.unexpectedEof, false)
  checkNested "discarded c" withoutC false
  -- Only a and b have probes when a supersedes the joint EOF. The trimmed
  -- decision for b must forget c before a later, independent EOF on c.
  let some trimmed ← b.withFailureReporting #[] "outer" .close <|
      Internal.attemptWithDisposition a #[] <| a.withForwardedSuppression bare do
        discard (older.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
        a.rethrowObserved (.unexpectedEof, false)
    | fail "lost the trimmed EOF"
  let some (.unexpectedEof, true) ← b.attemptObserved #[] (trimmed.rethrow a)
    | fail "trimming c discarded b's own suppression"
  checkProjected "expired c" (trimmed.rethrow a) false
  -- Only the projection onto c sees the temporary link to a. After it
  -- expires, b must still recognize c as a participant in the cached EOF.
  let some cached ← Internal.attemptWithDisposition relay #[]
      (ab.rethrowObserved (.unexpectedEof, true))
    | fail "lost cached EOF"
  let replay := cached.rethrow relay
  for (path, previous) in ("direct", replay) :: paths replay relay do
    checkProjected s!"projected {path}" (newer.withOperationGuards previous) true
    -- Receiving unmatched decisions alone does not make c a participant.
    checkProjected s!"unlinked {path}" previous false
  -- The newer throw reaches c through relay, but relay's suppression keeps
  -- c out of a's decision. A passive probe for c must not change b's suppression.
  let bc ← b.activateFor child
  let ar ← a.activateFor (bare.withDiagnosticGuards relay)
  let rc ← relay.activateFor child
  let some mixed ← Internal.attemptWithDisposition a #[]
      (relay.rethrowObserved (.unexpectedEof, true))
    | fail "lost mixed EOF"
  let forward := mixed.rethrow a
  -- Without the relay-to-c link, the discarded EOF on b and c is disjoint.
  for expectedB in [true, false] do
    let withLinks (action : IO Unit) :=
      if expectedB then rc.withOperationGuards action else action
    let forwarded := ar.withOperationGuards (withLinks (a.withForwardedSuppression bare forward))
    -- The outer forwarder handles the error after the temporary links expire.
    let nested := a.withForwardedSuppression bare forwarded
    let reporting := a.withFailureReporting #[] "middle" .flush forwarded
    let sequential :=
      ({ bare with close := forwarded }.withDiagnosticGuards a).closeAfter #[]
    let bareAtomic := (bare.withTerminalBatch fun _ => forwarded).closeAfter #[]
    let bareSequential := { bare with close := forwarded }.closeAfter #[]
    -- Capture before installing any passive probe. Only the combined
    -- disposition can carry c through recapture after the links expire.
    let some captured ← Internal.attemptWithDisposition a #[] forwarded
      | fail "lost the mixed EOF on capture"
    let plain := Internal.LifecycleFailure.ofError .unexpectedEof
    let recapture (failure : Internal.LifecycleFailure) : IO Unit := do
      let some replay ← Internal.attemptWithDisposition a #[] (failure.rethrow a)
          (some ("recapture", .flush))
        | fail "lost the combined EOF on recapture"
      replay.rethrow a
    for (path, escaping) in [
        ("direct", ar.withOperationGuards (withLinks forward)),
        ("independent relay", withLinks forward),
        ("forwarded", forwarded),
        ("nested", nested),
        ("reporting", reporting),
        ("sequential", sequential),
        ("bare atomic", bareAtomic),
        ("bare sequential", bareSequential),
        ("combine first", recapture (captured.combine plain)),
        ("combine second", recapture (plain.combine captured))] do
      let step : IO Unit := do
        discard (bc.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
        escaping
      let capture := Internal.attemptWithDisposition a #[] step
      let withC := c.withFailureReporting #[] "passive" .flush capture
      for (passive, attempt) in [(false, capture), (true, withC)] do
        let label := s!"{path} mixed EOF (overlap={expectedB}, passive={passive})"
        let some failure ← b.withFailureReporting #[] "outer" .close attempt
          | fail s!"{label} lost the forwarded EOF"
        let some (.unexpectedEof, suppressed) ← b.attemptObserved #[] (failure.rethrow a)
          | fail s!"{label} lost the replayed EOF"
        expectEq suppressed expectedB s!"{label} historical suppression for b"
  -- An explicit report belongs to c even though the escaping EOF on a
  -- shares no participants with the discarded EOF on b and c.
  for send in [false, true] do
    let cReports ← IO.mkRef (#[] : Array Diagnostic)
    let c := { c with diagnostic := fun d => cReports.modify (·.push d) }
    let claim := do
      if send then c.report unrelated
      c.withDiagnosticsSuppressed (pure ())
    let capture := Internal.attemptWithDisposition a #[] (do
      discard (bc.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
      claim
      a.rethrowObserved (.unexpectedEof, false))
    let some failure ← b.withFailureReporting #[] "outer" .close <|
        c.withFailureReporting #[] "passive" .flush capture
      | fail "lost the disjoint EOF"
    let some (.unexpectedEof, false) ← b.attemptObserved #[] (failure.rethrow a)
      | fail s!"unrelated report restored discarded suppression (send={send})"
    expectEq (← cReports.swap #[]) (if send then #[unrelated] else #[]) "original report on c"
    let some (.unexpectedEof, false) ← c.attemptObserved #[] (failure.rethrow c)
        (some (unrelated.component, unrelated.operation)) (fun _ => unrelated.message)
      | fail s!"lost the reportable EOF on c (send={send})"
    expectEq (← cReports.swap #[]) (if send then #[] else #[unrelated]) "report deduplication on c"
    -- A fresh throw still carries c's claim, with or without a report.
    let some fresh ← c.withFailureReporting #[] "outer" .flush <|
        Internal.attemptWithDisposition a #[] (claim *> throw IO.Error.unexpectedEof)
      | fail "lost the fresh EOF"
    let some (.unexpectedEof, true) ← c.attemptObserved #[] (fresh.rethrow a)
      | fail s!"fresh throw lost c's claim (send={send})"
    expectEq (← cReports.swap #[]) (if send then #[unrelated] else #[]) "fresh throw report on c"
  -- Only a suppressed both steps. A temporary link through partial
  -- participant c must keep b reportable when it later reconnects to a.
  let some first ← Internal.attemptWithDisposition a #[] (a.rethrowObserved (.unexpectedEof, true))
    | fail "lost the first EOF"
  let some second ← Internal.attemptWithDisposition a #[] (newer.rethrowObserved (.unexpectedEof, true))
    | fail "lost the second EOF"
  let combined := first.combine second
  let capture := Internal.attemptWithDisposition a #[] <|
    newer.withOperationGuards <| bc.withOperationGuards (combined.rethrow a)
  for attempt in [capture, c.withFailureReporting #[] "passive" .flush capture,
      b.withFailureReporting #[] "passive" .flush capture] do
    let some failure ← attempt | fail "lost the combined EOF"
    let some (.unexpectedEof, false) ← b.attemptObserved #[] (ab.withOperationGuards (failure.rethrow a))
      | fail "reconnection promoted a reportable peer"
  -- Only c links to b during recapture. Whether c is independent or common,
  -- b stays reportable and each original guard keeps its own decision.
  let some auxiliary ← Internal.attemptWithDisposition a #[]
      (a.withDiagnosticsSuppressed (c.rethrowObserved (.unexpectedEof, true)))
    | fail "lost the auxiliary EOF"
  for (label, seed, expectedC) in [
      ("independent partial", first.combine auxiliary, false),
      ("historical common", second.combine second, true),
      ("independent suppressed", auxiliary, true)] do
    let checkReconnection (label : String) (failure : Internal.LifecycleFailure) := do
      let some (.unexpectedEof, false) ←
          b.attemptObserved #[] (ab.withOperationGuards (failure.rethrow a))
        | fail s!"{label} reconnection promoted a reportable peer"
      let some (.unexpectedEof, true) ← a.attemptObserved #[] (failure.rethrow a)
        | fail s!"{label} lost a's suppression"
      let some (.unexpectedEof, suppressed) ← c.attemptObserved #[] (failure.rethrow a)
        | fail s!"{label} lost the EOF for c"
      expectEq suppressed expectedC s!"{label} decision for c"
    let capture := Internal.attemptWithDisposition a #[] <|
      bc.withOperationGuards (seed.rethrow a)
    for (probe, attempt) in [("none", capture),
        ("c", c.withFailureReporting #[] "passive" .flush capture),
        ("b", b.withFailureReporting #[] "passive" .flush capture)] do
      let label := s!"{label} (passive={probe})"
      let some failure ← attempt | fail s!"{label} lost the recaptured EOF"
      checkReconnection label failure
    -- Connect c to b only after the replay has already reached its probes.
    -- The escaping failure must remember b even after that link retires.
    let held ← IO.mkRef (none : Option DuplicateSuppressor)
    let delayed := do
      try
        seed.rethrow a
      finally
        held.set (some (← DuplicateSuppressor.start child b))
    for (path, step) in paths delayed relay do
      let capture := Internal.attemptWithDisposition a #[] step
      for (passive, attempt) in [(false, capture),
          (true, c.withFailureReporting #[] "passive" .flush capture)] do
        let label := s!"{label} late link via {path} (passive={passive})"
        let some failure ← attempt | fail s!"{label} lost the recaptured EOF"
        let some link ← held.swap none | fail s!"{label} missing temporary link"
        link.close
        expectNoLinks s!"{label} retained the temporary link"
        checkReconnection label failure
  let held ← IO.mkRef (none : Option DuplicateSuppressor)
  let delayed : IO Unit := do
    discard (newer.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
    try
      a.rethrowObserved (.unexpectedEof, false)
    finally
      held.set (some (← DuplicateSuppressor.start child b))

  -- Only a passive probe for c retains its own decision from the discarded
  -- EOF. Relaying it across the new link must not replace b's earlier decision.
  for (path, step) in paths delayed relay do
    for (wrapper, action) in [("direct", step),
        ("nested", relay.withForwardedSuppression bare step),
        ("reporting", relay.withFailureReporting #[] "middle" .flush step)] do
      let capture := Internal.attemptWithDisposition a #[] do
        discard (ab.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
        action
      for (passive, attempt) in [(false, capture),
          (true, c.withFailureReporting #[] "passive" .flush capture)] do
        let label := s!"{path} via {wrapper} (passive={passive})"
        let some failure ← b.withFailureReporting #[] "outer" .close attempt
          | fail s!"{label} lost the EOF"
        let some link ← held.swap none | fail s!"{label} missing temporary link"
        link.close
        expectNoLinks label
        let some (.unexpectedEof, true) ← b.attemptObserved #[] (failure.rethrow a)
          | fail s!"{label} erased b's historical suppression"
        let some (.unexpectedEof, suppressed) ← c.attemptObserved #[] (failure.rethrow a)
          | fail s!"{label} lost the EOF for c"
        expectEq suppressed passive s!"{label} own decision for c"
  -- The a-c link appears only after a's reportable EOF. A passive probe
  -- retains c's earlier suppression, but it cannot pass that decision to b.
  let lateAC : IO Unit := do
    discard (newer.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
    try
      a.rethrowObserved (.unexpectedEof, false)
    finally
      held.set (some (← DuplicateSuppressor.start child a))
  -- Swap links between forwarders. The inner forwarder's view of c must
  -- not override c's own frozen decision or reach b through the new link.
  let relink : IO Unit := a.withForwardedSuppression bare do
    try
      a.withForwardedSuppression bare lateAC
    finally
      let some link ← held.swap none | fail "missing a-c link"
      link.close
      held.set (some (← DuplicateSuppressor.start child b))
  let capture := Internal.attemptWithDisposition relay #[] do
    discard (ab.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
    relink
  let nested (outer inner : RuntimeServices) :=
    outer.withFailureReporting #[] "outer" .flush <|
      inner.withFailureReporting #[] "inner" .flush capture
  for (order, attempt, passiveC) in [("a,c", nested a c, true), ("c,a", nested c a, true),
      ("a", a.withFailureReporting #[] "outer" .flush capture, false)] do
    let label := s!"nested late links ({order})"
    let some failure ← b.withFailureReporting #[] "b" .close attempt
      | fail s!"{label} missing forwarded EOF"
    let some link ← held.swap none | fail s!"{label} missing b-c link"
    link.close
    expectNoLinks label
    let some (.unexpectedEof, true) ← b.attemptObserved #[] (failure.rethrow relay)
      | fail s!"{label} erased b's historical suppression"
    let some (.unexpectedEof, suppressed) ← c.attemptObserved #[] (failure.rethrow relay)
      | fail s!"{label} missing EOF for c"
    expectEq suppressed passiveC s!"{label} own decision for c"
    expect (← Internal.diagnosticObserversEmpty) s!"{label} leaked observers"
  let captureAC := Internal.attemptWithDisposition a #[] (a.withForwardedSuppression bare lateAC)
  for (passive, attempt) in [(false, captureAC),
      (true, c.withFailureReporting #[] "passive" .flush captureAC)] do
    let label := s!"late a-c link (passive={passive})"
    let some seed ← attempt | fail s!"{label} missing forwarded EOF"
    let some link ← held.swap none | fail s!"{label} missing temporary link"
    link.close
    expectNoLinks label
    let some recaptured ← Internal.attemptWithDisposition c #[] (seed.rethrow a)
      | fail s!"{label} missing recaptured EOF"
    let replay := recaptured.rethrow c
    let some (.unexpectedEof, false) ← b.attemptObserved #[] (bc.withOperationGuards replay)
      | fail s!"{label} historical suppression escaped from c to b"
    let some (.unexpectedEof, suppressed) ← c.attemptObserved #[] replay
      | fail s!"{label} missing EOF for c"
    expectEq suppressed passive s!"{label} own decision for c"
    for claim in [false, true] do
      let step := if claim then c.withDiagnosticsSuppressed replay else replay
      for (path, action) in [
          ("b", b.withFailureReporting #[] "middle" .flush (bc.withOperationGuards step)),
          ("bc", bc.withFailureReporting #[] "middle" .flush step)] do
        for (name, observer, expected) in [("b", b, claim), ("c", c, passive || claim)] do
          let some (.unexpectedEof, quiet) ← observer.attemptObserved #[] action
            | fail s!"{label} missing EOF for {name} via {path}"
          expectEq quiet expected s!"{label} decision for {name} via {path} (claim={claim})"
    -- A new claim during recapture can also reach b when it links later.
    let some claimed ← Internal.attemptWithDisposition c #[]
        (c.withDiagnosticsSuppressed (seed.rethrow a)) (some ("recapture", .flush))
      | fail s!"{label} missing claimed EOF"
    let some (.unexpectedEof, true) ← b.attemptObserved #[] (bc.withOperationGuards (claimed.rethrow c))
      | fail s!"{label} live claim on c did not suppress b"
    if passive then
      -- Suppressing a separate step does not make the first step's claim live.
      let some quiet ← Internal.attemptWithDisposition c #[] (c.rethrowObserved (.unexpectedEof, true))
        | fail "missing independently suppressed EOF"
      for both in [recaptured.combine quiet, quiet.combine recaptured] do
        let some (.unexpectedEof, true) ← c.attemptObserved #[] (both.rethrow c)
          | fail "combining steps lost c's own suppression"
        let some (.unexpectedEof, false) ← b.attemptObserved #[] (bc.withOperationGuards (both.rethrow c))
          | fail "combining steps spread c's frozen suppression to b"
  -- A passive probe for c must not restore a discarded replay on b.
  let capture := Internal.attemptWithDisposition a #[] do
    discard (newer.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
    a.rethrowObserved (.unexpectedEof, false)
  let some plain ← capture | fail "missing plain EOF"
  let some frozen ← c.withFailureReporting #[] "passive" .flush capture
    | fail "missing frozen EOF"
  for seed in [plain, frozen] do
    let some failure ← b.withFailureReporting #[] "outer" .close <|
        Internal.attemptWithDisposition a #[] (do
          discard (b.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
          newer.withOperationGuards <| bc.withOperationGuards <|
            seed.rethrow a)
      | fail "lost EOF"
    let some (.unexpectedEof, false) ← b.attemptObserved #[] (failure.rethrow a)
      | fail "restored discarded suppression"
  -- Recapturing c's decision must not let it reach b on a later replay.
  let some recaptured ← Internal.attemptWithDisposition c #[] (frozen.rethrow a)
    | fail "lost recaptured EOF"
  for seed in [frozen, recaptured] do
    let some failure ← b.withFailureReporting #[] "outer" .close <|
        Internal.attemptWithDisposition a #[] (do
          discard (ab.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
          bc.withOperationGuards (seed.rethrow a))
      | fail "lost EOF"
    let some (.unexpectedEof, true) ← b.attemptObserved #[] (failure.rethrow a)
      | fail "recapture erased historical suppression"
  -- With only b and c linked, forwarding or rethrowing on c is not a new claim.
  let observe (step : IO Unit) := b.attemptObserved #[] (bc.withOperationGuards step)
  let forwarded := c.withForwardedSuppression bare (frozen.rethrow a)
  for (label, step) in [("direct", frozen.rethrow a), ("forwarded", forwarded),
      ("through c", frozen.rethrow c), ("recaptured", recaptured.rethrow c)] do
    let some (.unexpectedEof, false) ← observe step
      | fail s!"{label} replay spread c's frozen suppression to b"
  let some (.unexpectedEof, true) ← c.attemptObserved #[] (recaptured.rethrow c)
    | fail "recapture lost c's own suppression"
  let some (.unexpectedEof, false) ← c.withFailureReporting #[] "outer" .flush (observe forwarded)
    | fail "enclosing probe spread c's frozen suppression to b"
  let some (.unexpectedEof, true) ← observe (c.withDiagnosticsSuppressed forwarded)
    | fail "live claim on c did not suppress b"
  -- A joint capture must preserve c's frozen decision without giving it to b.
  let some captured ← Internal.attemptWithDisposition bc #[] (frozen.rethrow a)
    | fail "missing EOF"
  let some (.unexpectedEof, false) ← b.attemptObserved #[] (captured.rethrow c)
    | fail "frozen suppression spread to b"
  let some (.unexpectedEof, false) ← b.attemptObserved #[] (captured.rethrow b)
    | fail "rethrow on b inherited c's frozen suppression"
  let some (.unexpectedEof, true) ← c.attemptObserved #[] (captured.rethrow c)
    | fail "joint capture lost c's own suppression"
  -- Only a live claim inside the step should suppress b across a bare close.
  for claim in [false, true] do
    let step := if claim then c.withDiagnosticsSuppressed (frozen.rethrow a) else frozen.rethrow a
    for (label, action) in [("direct", step),
        ("bare atomic", (bare.withTerminalBatch fun _ => step).closeAfter #[]),
        ("bare sequential", { bare with close := step }.closeAfter #[])] do
      let middle := bc.withFailureReporting #[] "middle" .close action
      let some (.unexpectedEof, suppressed) ← b.attemptObserved #[] middle
        | fail s!"{label} lost the EOF for b (claim={claim})"
      expectEq suppressed claim s!"{label} suppression for b (claim={claim})"
      let some (.unexpectedEof, true) ← c.attemptObserved #[] middle
        | fail s!"{label} lost c's own suppression (claim={claim})"
  -- The newer replay from a reaches b through c, even when the discarded
  -- replay overlaps a. A frozen c retains its own decision along that path.
  let checkBridge (label : String) (seed : Internal.LifecycleFailure) (quietA quietC : Bool) := do
    let replay := newer.withOperationGuards <| bc.withOperationGuards (seed.rethrow a)
    let some failure ← b.withFailureReporting #[] "outer" .close <|
        Internal.attemptWithDisposition a #[] (do
          discard (ab.rethrowObserved (.unexpectedEof, !quietA) : IO Unit).toBaseIO
          replay)
      | fail s!"{label} lost the overlapping EOF"
    for (name, observer, expected) in [("b", b, quietA), ("c", c, quietC)] do
      let some (.unexpectedEof, suppressed) ← observer.attemptObserved #[] (failure.rethrow a)
        | fail s!"{label} lost the replay for {name}"
      expectEq suppressed expected s!"{label} decision for {name}"
  checkBridge "reportable a" plain false false
  checkBridge "reportable a, frozen c" frozen false true
  for quietC in [false, true] do
    let capture := Internal.attemptWithDisposition a #[] do
      discard (newer.rethrowObserved (.unexpectedEof, quietC) : IO Unit).toBaseIO
      a.rethrowObserved (.unexpectedEof, true)
    let some plain ← capture | fail "missing suppressed EOF"
    let some frozen ← c.withFailureReporting #[] "passive" .flush capture
      | fail "missing suppressed EOF with frozen c"
    checkBridge "suppressed a" plain true true
    checkBridge s!"suppressed a, frozen c={quietC}" frozen true quietC
    -- The a-b link reaches b while c's decision remains independent.
    let replay := ab.withOperationGuards (frozen.rethrow c)
    if quietC then
      let some (.unexpectedEof, true) ← c.attemptObserved #[] (bc.withOperationGuards replay)
        | fail "direct replay lost c's frozen suppression"
      let some captured ← Internal.attemptWithDisposition bc #[] replay
        | fail "missing joint EOF"
      for (label, step) in [("joint recapture", captured.rethrow c),
          ("joint reporting", bc.withFailureReporting #[] "middle" .close replay)] do
        let some (.unexpectedEof, true) ← c.attemptObserved #[] step
          | fail s!"{label} erased c's frozen suppression"
        let some (.unexpectedEof, false) ← b.attemptObserved #[] step
          | fail s!"{label} spread c's frozen suppression to b"
    -- A live claim on b covers both guards, even if c was reportable.
    let some claimed ← Internal.attemptWithDisposition bc #[] (b.withDiagnosticsSuppressed replay)
      | fail "missing jointly suppressed EOF"
    for (name, observer) in [("b", b), ("c", c)] do
      let some (.unexpectedEof, true) ← observer.attemptObserved #[] (claimed.rethrow c)
        | fail s!"joint capture lost the live claim for {name} (quietC={quietC})"
  expectNoLinks "overlapping replays retained a view"
  expect (← Internal.diagnosticObserversEmpty) "overlapping replays leaked observers"

private def testSynthesizedReplayPeers : IO Unit := do
  let a ← ({} : RuntimeServices).activate
  let b ← ({} : RuntimeServices).activate
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let c ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let bare : StartedAppender := { name := "bare", append := fun _ => pure () }
  let child := bare.withDiagnosticGuards c
  let bcView ← b.activateFor child
  let ac ← IO.mkRef (none : Option DuplicateSuppressor)
  let bc ← IO.mkRef (none : Option DuplicateSuppressor)
  let late : IO Unit := do
    try
      a.rethrowObserved (.unexpectedEof, true)
    finally
      ac.set (some (← DuplicateSuppressor.start child a))
  let early : IO Unit := do
    ac.set (some (← DuplicateSuppressor.start child a))
    a.rethrowObserved (.unexpectedEof, true)
  let check (label : String) (step : IO Unit) (expected : Bool)
      (coexist := false) (claim := false) := do
    let throughC (step : IO Unit) : IO Unit :=
      c.withFailureReporting #[] "c" .flush do
        try
          step
        finally
          if !coexist then
            let some link ← ac.swap none | fail "missing a-c link"
            link.close
          -- Only c observes this claim, before b is linked.
          if claim then c.withDiagnosticsSuppressed (pure ())
          bc.set (some (← DuplicateSuppressor.start child b))
    let result ← b.attemptObserved #[] (throughC step)
    let some link ← bc.swap none | fail "missing b-c link"
    link.close
    if coexist then
      let some link ← ac.swap none | fail "missing coexisting a-c link"
      link.close
    let label := s!"{label} (coexist={coexist}, claim={claim})"
    expectNoLinks label
    expect (← Internal.diagnosticObserversEmpty) s!"{label} leaked observers"
    expectEq (← reports.swap #[]) #[] s!"{label} lost c's own suppression"
    let some (.unexpectedEof, quiet) := result | fail s!"{label} lost the EOF for b"
    expectEq quiet expected s!"{label} suppression for b"
  for (label, step) in [
      ("forwarding", a.withForwardedSuppression bare late),
      ("reporting", a.withFailureReporting #[] "a" .flush late),
      ("linked at original throw", early),
      ("carried origin", a.withFailureReporting #[] "a" .flush early)] do
    check label step false
    check label step true (claim := true)
    -- Both links are live at c's rethrow or at a's throw, respectively.
    check label step true (coexist := true)
    check s!"{label} with b already linked" (bcView.withOperationGuards step) true

private def testFreshForwardedParticipants : IO Unit := do
  let a ← ({} : RuntimeServices).activate
  let b ← ({} : RuntimeServices).activate
  let c ← ({} : RuntimeServices).activate
  let bare : StartedAppender := { name := "bare", append := fun _ => pure () }
  let joint ← a.activateFor (bare.withDiagnosticGuards c)
  for (guards, participants) in [(a, [a]), (joint, [a, c])] do
    let leaf := { bare with flush := throw IO.Error.unexpectedEof }.withDiagnosticGuards guards
    for suppressed in [false, true] do
      for closeFails in [true, false] do
        let sink ← (AppenderSpec.custom "sink" fun _ => pure {
          append := bare.append
          flush := if suppressed then a.withDiagnosticsSuppressed leaf.flush else leaf.flush
          close := if closeFails then throw IO.Error.unexpectedEof else pure ()
        }).start b
        discard (b.withDiagnosticsSuppressed sink.close).toBaseIO
        -- The leaf can suppress a lone flush failure, but it never participated in close.
        for participant in participants do
          let some (_, quiet) ← participant.attemptObserved #[]
              (sink.withDiagnosticGuards participant).flush
            | fail "reconnected leaf lost the cached failure"
          expectEq quiet (suppressed && !closeFails)
            s!"reconnected leaf (guards={participants.length}, suppressed={suppressed}, close={closeFails})"
        let some (_, true) ← b.attemptObserved #[] sink.flush
          | fail "serialized sink lost its own suppression"
  expectNoLinks "forwarded lifecycle failure retained a view"

private def testSingleFrameDelivery : IO Unit := do
  let third ← ({} : RuntimeServices).activate
  let other ← ({} : RuntimeServices).activate
  let fallback : RuntimeServices := {}
  let bare : StartedAppender := { name := "bare", append := fun _ => pure () }
  let some failure ← fallback.withFailureReporting #[] "aux" .close <|
      Internal.attemptWithDisposition third #[]
        (fallback.rethrowObserved (.unexpectedEof, true))
    | fail "lost the auxiliary EOF"
  let replay := failure.rethrow third
  let discardInner (services : RuntimeServices) (cleanup : IO Unit) :=
    services.attemptObserved #[] do
      try
        services.rethrowObserved (.unexpectedEof, true)
      finally
        services.withFailureReporting #[] "inner" .flush do
          discard cleanup.toBaseIO
  -- Neither participant matches. Even a carrier for unmatched decisions
  -- belongs to the inner reporting call until the error escapes it.
  let some (.unexpectedEof, true) ← discardInner other replay
    | fail "unmatched cleanup replaced the outer EOF"

  let paths (action : IO Unit) := [
    ("direct", action), ("forwarded", third.withForwardedSuppression bare action),
    ("bare atomic", (bare.withTerminalBatch fun _ => action).closeAfter #[]),
    ("bare sequential", { bare with close := action }.closeAfter #[])]
  -- A single unmatched primary needs a carrier even without a report or
  -- auxiliary guard. It must remain suppressed only for the original owner.
  for (label, action) in paths (third.rethrowObserved (.unexpectedEof, true)) do
    let some relayed ← Internal.attemptWithDisposition other #[] action
      | fail s!"{label} lost the unmatched primary EOF"
    let some (.unexpectedEof, true) ← third.attemptObserved #[] (relayed.rethrow other)
      | fail s!"{label} lost the unmatched primary's suppression"
    let some (.unexpectedEof, false) ← other.attemptObserved #[] (relayed.rethrow other)
      | fail s!"{label} suppressed an unrelated observer"

  for (label, action) in paths replay do
    -- The auxiliary probe must not advance the enclosing capture's token.
    let some (.unexpectedEof, true) ← fallback.withFailureReporting #[] "aux" .close <|
        discardInner third action
      | fail s!"{label} cleanup reached the outer fallback probe"
    -- On propagation the same probe must receive the inner call's new token.
    let some relayed ← fallback.withFailureReporting #[] "aux" .close <|
        Internal.attemptWithDisposition third #[] <|
          third.withFailureReporting #[] "middle" .flush action
      | fail s!"{label} lost the relayed EOF"
    let some (.unexpectedEof, true) ← fallback.attemptObserved #[] (relayed.rethrow third)
      | fail s!"{label} lost fallback suppression across the middle observer"
    let some (.unexpectedEof, false) ← third.attemptObserved #[] (relayed.rethrow third)
      | fail s!"{label} transferred fallback suppression to the middle observer"

  -- Recapture on the suppressed tree, then reconnect the original primary.
  let some relayed ← Internal.attemptWithDisposition fallback #[] replay
    | fail "lost the EOF recaptured through the fallback"
  let middle := third.withFailureReporting #[bare.withDiagnosticGuards fallback]
    "middle" .flush (relayed.rethrow fallback)
  let some (.unexpectedEof, false) ← third.attemptObserved #[] middle
    | fail "reconnection promoted a historical reportable participant"

  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let other := { other with diagnostic := owner.diagnostic }
  let diagnostic : Diagnostic := { component := "sink", operation := .close, message := "failed" }
  let flushing := { diagnostic with operation := .flush }
  let linked ← owner.activateFor (bare.withDiagnosticGuards other)
  let capture (services : RuntimeServices) (report : Diagnostic) :=
    linked.withOperationGuards <| Internal.attemptWithDisposition services #[] do
      other.report report
      fail "failed"
  let some auxiliary ← owner.withFailureReporting #[] "aux" .close (capture third flushing)
    | fail "lost the auxiliary shared report"
  expectEq (← reports.swap #[]) #[flushing] "original auxiliary flush report"
  for (label, action) in paths (auxiliary.rethrow third) do
    let some relayed ← other.withFailureReporting #[] "aux" .close <|
        Internal.attemptWithDisposition third #[] <|
          third.withFailureReporting #[] "middle" .flush action
      | fail s!"{label} lost the relayed auxiliary report"
    let observed := other.withFailureReporting #[] "sink" .flush (relayed.rethrow third)
    expectError observed "failed" s!"{label} relayed auxiliary failure"
    expectEq (← reports.swap #[]) #[] s!"{label} repeated the auxiliary flush report"

  -- Both failures have the same error and a report owned by the separated
  -- peer. Only the second failure's close report should survive.
  let some together ← capture owner flushing | fail "lost the shared flush failure"
  let some newer ← capture owner diagnostic | fail "lost the shared close failure"
  expectEq (← reports.swap #[]) #[flushing, diagnostic] "original shared reports"
  let observed := other.withFailureReporting #[] "sink" .flush do
    discard (together.rethrow owner).toBaseIO
    newer.rethrow owner
  expectError observed "failed" "superseding a report-only replay"
  expectEq (← reports.get) #[flushing] "discarded flush report silenced a newer failure"
  expectNoLinks "single-frame delivery leaked a view"
  expect (← Internal.diagnosticObserversEmpty) "single-frame delivery leaked observers"

private def testLifecycleExplicitReports : IO Unit := do
  let reports ← IO.mkRef (#[] : Array Diagnostic)
  let owner ← ({ diagnostic := fun d => reports.modify (·.push d) } : RuntimeServices).activate
  let diagnostic : Diagnostic := { component := "sink", operation := .close, message := "failed" }
  for flush in [false, true] do
    let spec := AppenderSpec.custom "sink" fun services => do
      let failure : IO Unit := do
        services.report diagnostic
        fail "failed"
      return {
        append := fun _ => pure ()
        flush := if flush then failure else pure ()
        close := if flush then pure () else failure
      }
    for (label, sink) in [("serialized", spec), ("async", spec.async),
        ("duplicate suppressor", spec.suppressDuplicates)] do
      let runtime ← ({ appenders := #[sink], services := owner } : Loggers.LogConfig).start
      let step := if flush then "final flush" else "close"
      expectError runtime.close "failed" s!"{label} {step}"
      expectEq (← reports.swap #[]) #[diagnostic] s!"{label} explicitly reported {step} once"
      for replay in [runtime.close, runtime.flush] do
        expectError (owner.withFailureReporting #[] "sink" .close replay) "failed" s!"{label} replay"
        expectEq (← reports.get) #[] s!"{label} replay lost the explicit {step} report"

  -- The two failed steps report on different trees. Replaying the combined
  -- failure must deduplicate both the primary and the auxiliary report.
  let other ← ({ diagnostic := owner.diagnostic } : RuntimeServices).activate
  let flushing := { diagnostic with operation := .flush }
  let observed := owner.withFailureReporting #[] "sink" .close do
    let some first ← Internal.attemptWithDisposition other #[] (do
        other.report flushing
        fail "failed") | fail "lost the first lifecycle failure"
    let some next ← Internal.attemptWithDisposition other #[] (do
        owner.report diagnostic
        fail "failed") | fail "lost the second lifecycle failure"
    other.withFailureReporting #[] "sink" .flush ((first.combine next).rethrow other)
  expectError observed "failed" "combined explicitly reported lifecycle failures"
  expectEq (← reports.swap #[]) #[flushing, diagnostic] "combined lifecycle reports on independent trees"

  -- Two auxiliary probes saw different reports. Reconnecting their guards
  -- delivers both to one observer without changing who reported each one.
  let third ← ({} : RuntimeServices).activate
  let capture (children : Array StartedAppender) (claim : Bool)
      (report? : Option (String × DiagnosticOperation) := none) :=
    owner.withFailureReporting #[] "sink" .close <|
      other.withFailureReporting #[] "sink" .flush <|
        Internal.attemptWithDisposition third children (report? := report?) do
          owner.report diagnostic
          other.report flushing
          if claim then owner.withDiagnosticsSuppressed (pure ())
          fail "failed"
  let some failure ← capture #[] false | fail "lost the auxiliary reports"
  expectEq (← reports.swap #[]) #[diagnostic, flushing] "original auxiliary reports"
  let bare : StartedAppender := { name := "bare", append := fun _ => pure () }
  let child := bare.withDiagnosticGuards other
  let shared := child.withDiagnosticGuards owner

  -- Both peers own the cached report. While they remain linked, the inner
  -- observer consumes the entire cleanup replay, including the outer peer's copy.
  let all ← owner.activateFor (child.withDiagnosticGuards third)
  let pair ← other.activateFor (bare.withDiagnosticGuards third)
  let some together ← all.withOperationGuards <|
      Internal.attemptWithDisposition owner #[] (do
        other.report flushing
        fail "failed") | fail "lost the shared cleanup report"
  expectEq (← reports.swap #[]) #[flushing] "original shared cleanup report"
  let observed : IO Unit := pair.withOperationGuards <|
    other.withFailureReporting #[] "sink" .flush do
      try
        other.rethrowObserved (.userError "failed", false)
      finally
        third.withFailureReporting #[] "inner" .close do
          discard (together.rethrow owner).toBaseIO
  expectError observed "failed" "discarded cleanup on linked reporting guards"
  expectEq (← reports.swap #[]) #[flushing] "cleanup bypassed the inner reporting guard"

  for (source, own, peer) in [(owner, diagnostic, flushing), (other, flushing, diagnostic)] do
    let observe := fun d : Diagnostic =>
      source.withFailureReporting #[] d.component d.operation (failure.rethrow third)
    expectError (observe own) "failed" "own auxiliary replay"
    expectError (observe peer) "failed" "independent auxiliary replay"
    expectEq (← reports.swap #[]) #[peer] "only the reporting guard deduplicates"
    let linked := owner.withForwardedSuppression child
    expectError (linked (observe own)) "failed" "reconnected own replay"
    expectError (linked (observe peer)) "failed" "reconnected peer replay"
    expectEq (← reports.swap #[]) #[peer] "reconnection transferred an auxiliary report"
    let joint := source.withFailureReporting #[shared] peer.component peer.operation
      (failure.rethrow third)
    expectError joint "failed" "observer covering both auxiliary guards"
    expectEq (← reports.get) #[] "reconnection lost an auxiliary report"

  -- Only owner claimed suppression. The peer can be a second auxiliary
  -- probe or a participant whose original link to third has expired.
  for (children, report?) in [(#[], none), (#[child], none), (#[], some ("capture", .flush))] do
    let some failure ← capture children true report? | fail "lost the auxiliary claim"
    expectEq (← reports.swap #[]) #[diagnostic, flushing] "reports before the auxiliary claim"
    -- Only owner has a live probe. Carrying the absent peer's report must
    -- leave the decision already delivered to owner intact.
    let some relayed ← Internal.attemptWithDisposition owner #[] (failure.rethrow third)
      | fail "lost the independent owner replay"
    let some (.userError "failed", true) ← owner.attemptObserved #[] (relayed.rethrow owner)
      | fail "an unobserved peer erased the owner's suppression"
    let observed := other.withFailureReporting #[] "sink" .flush (relayed.rethrow owner)
    expectError observed "failed" "independent peer replay"
    expectEq (← reports.swap #[]) #[] "recapture lost the absent peer's report"
    for (source, claimed) in [(other, false), (owner, true)] do
      let result ← owner.withForwardedSuppression child
        (source.attemptObserved #[] (failure.rethrow third))
      let some (.userError "failed", suppressed) := result | fail "lost the reconnected failure"
      expectEq suppressed claimed "reconnected auxiliary suppression"

  -- The fallback can reach third through the middle observer, but third
  -- cannot reach the fallback. Each keeps its own decision on rethrow.
  let fallback : RuntimeServices := {}
  let some failure ← fallback.withFailureReporting #[] "aux" .close <|
      Internal.attemptWithDisposition third #[]
        (fallback.rethrowObserved (.unexpectedEof, true))
    | fail "lost the auxiliary EOF"
  let some (.unexpectedEof, false) ← third.attemptObserved #[] (failure.rethrow third)
    | fail "the auxiliary fallback suppressed the primary observer"
  -- A temporary fallback probe must respect the same inner observer as a
  -- direct replay. Neither cleanup escapes to the enclosing capture.
  for (label, cleanup) in [("direct", failure.rethrow third),
      ("forwarded", fallback.withForwardedSuppression bare (failure.rethrow third))] do
    let result ← third.attemptObserved #[] do
      try
        third.rethrowObserved (.unexpectedEof, true)
      finally
        third.withFailureReporting #[] "inner" .flush do
          discard cleanup.toBaseIO
    let some (.unexpectedEof, true) := result
      | fail s!"{label} auxiliary cleanup replaced the primary EOF decision"

  -- None of these callbacks has a fallback probe. The escaping failure
  -- must still carry the fallback decision until it reaches one.
  let atomic := bare.withTerminalBatch fun _ => failure.rethrow third
  let sequential := { bare with close := failure.rethrow third }
  for (label, action) in [
      ("reporting", third.withFailureReporting #[] "middle" .flush (failure.rethrow third)),
      ("bare atomic", atomic.closeAfter #[]), ("bare sequential", sequential.closeAfter #[])] do
    let some relayed ← Internal.attemptWithDisposition third #[] action
      | fail s!"{label} lost the relayed EOF"
    let some (.unexpectedEof, true) ← fallback.attemptObserved #[] (relayed.rethrow third)
      | fail s!"{label} lost the unprobed fallback decision"

  let middle := third.withFailureReporting #[bare.withDiagnosticGuards fallback]
    "middle" .flush (failure.rethrow third)
  let some (.unexpectedEof, true) ← fallback.attemptObserved #[] middle
    | fail "the primary replay overwrote the fallback's suppression"
  let some (.unexpectedEof, false) ← third.attemptObserved #[] middle
    | fail "the middle observer transferred fallback suppression to third"

  -- Recapture with no fallback probe, then reconnect through the middle observer.
  let some relayed ← Internal.attemptWithDisposition third #[] (failure.rethrow third)
    | fail "lost the relayed EOF"
  let middle := third.withFailureReporting #[bare.withDiagnosticGuards fallback]
    "middle" .flush (relayed.rethrow third)
  let some (.unexpectedEof, true) ← fallback.attemptObserved #[] middle
    | fail "recapture lost the fallback's suppression"

  -- A carried fallback decision contributes once per failed step, just
  -- like a directly probed decision. Missing a step makes it reportable.
  for (next, expected) in [(failure, true), (Internal.LifecycleFailure.ofError .unexpectedEof, false)] do
    let some (.unexpectedEof, suppressed) ← fallback.attemptObserved #[]
        ((relayed.combine next).rethrow third)
      | fail "lost the combined fallback EOF"
    expectEq suppressed expected "combining carried and directly observed decisions"

  -- Forwarding may temporarily supply the missing probe or leave it absent.
  -- A newer throw and an isolated, discarded callback must both start clean.
  let replay := failure.rethrow third
  let newer : IO Unit := do
    discard replay.toBaseIO
    third.rethrowObserved (.unexpectedEof, false)
  let isolated : IO Unit := do
    withIsolatedReplays (discard replay.toBaseIO)
    throw IO.Error.unexpectedEof
  for (label, action, expected) in [
      ("unprobed", third.withForwardedSuppression bare replay, true),
      ("temporary probe", fallback.withForwardedSuppression bare replay, true),
      ("superseded", newer, false), ("discarded", isolated, false)] do
    let some relayed ← Internal.attemptWithDisposition third #[] action
      | fail s!"{label} lost the relayed EOF"
    let some (.unexpectedEof, suppressed) ← fallback.attemptObserved #[] (relayed.rethrow third)
      | fail s!"{label} lost the fallback EOF"
    expectEq suppressed expected s!"{label} fallback decision"

  -- Only the unprobed fallback sees the newer throw in this attempt.
  let some relayed ← Internal.attemptWithDisposition other #[] (do
      discard (other.rethrowObserved (.unexpectedEof, true) : IO Unit).toBaseIO
      replay) | fail "lost the unprobed EOF"
  let some (.unexpectedEof, false) ← other.attemptObserved #[] (relayed.rethrow other)
    | fail "an older primary decision superseded the unprobed EOF"
  let some (.unexpectedEof, true) ← fallback.attemptObserved #[] (relayed.rethrow other)
    | fail "the unprobed EOF lost its decision"
  let some different ← Internal.attemptWithDisposition third #[] (do
      discard replay.toBaseIO
      fail "end of file") | fail "lost the identically rendered user error"
  let some (.userError "end of file", false) ← fallback.attemptObserved #[] (different.rethrow third)
    | fail "an unprobed EOF matched a different error constructor"

  -- The hook overlaps only the inner report. An earlier claim by owner
  -- must not prevent the live hook from suppressing other as well.
  for claim in [false, true] do
    let some failure ← capture #[] claim | fail "lost the failure before the live hook"
    expectEq (← reports.swap #[]) #[diagnostic, flushing] "reports before the live hook"
    let start ← Gate.new
    let hook ← Gate.new
    let busy := { other with diagnostic := fun _ => hook.enter }
    let task ← IO.asTask (start.enter *> busy.report diagnostic) .dedicated
    let observed := other.withFailureReporting #[] "outer" .append do
      try
        other.withFailureReporting #[shared] "inner" .append do
          try failure.rethrow third
          finally start.release *> hook.waitEntered
      finally
        hook.release
        waitTask task
    expectError observed "failed" "overlapping hook on a partial participant"
    expectEq (← reports.swap #[]) #[] s!"outer observer lost the live hook (claim={claim})"

  -- Guards linked at report time retain the report even after separation.
  let some together ← Internal.attemptWithDisposition owner #[child] (do
      other.report flushing
      fail "failed") | fail "lost the shared report"
  expectEq (← reports.swap #[]) #[flushing] "original shared report"
  for source in [owner, other] do
    let observed := source.withFailureReporting #[] "sink" .flush (together.rethrow owner)
    expectError observed "failed" "originally linked replay"
    expectEq (← reports.get) #[] "separation lost a shared report"

  -- The operation link is temporary. Only owner participates in the attempt,
  -- but other issued the report and still owns it after the link expires.
  let linked ← owner.activateFor child
  let some together ← linked.withOperationGuards <|
      Internal.attemptWithDisposition owner #[] (do
        other.report flushing
        fail "failed") | fail "lost the temporarily shared report"
  expectEq (← reports.swap #[]) #[flushing] "original temporarily shared report"
  expectNoLinks "temporary operation link survived capture"
  let observed := other.withFailureReporting #[] "sink" .flush (together.rethrow owner)
  expectError observed "failed" "replay after separation"
  expectEq (← reports.swap #[]) #[] "the reporting guard repeated its own report"
  let distinct := { flushing with component := "other-component" }
  let observed := other.withFailureReporting #[] distinct.component .flush (together.rethrow owner)
  expectError observed "failed" "distinct diagnostic after separation"
  expectEq (← reports.swap #[]) #[distinct] "the cached report silenced a distinct diagnostic"
  let outsider := { third with diagnostic := owner.diagnostic }
  let observed := outsider.withFailureReporting #[] "sink" .flush (together.rethrow outsider)
  expectError observed "failed" "replay through an unrelated owner"
  expectEq (← reports.swap #[]) #[flushing] "replay transferred the report to an unrelated owner"

  -- This report has no parallel decision to carry it. Recapture it both
  -- without a probe and with a probe for the report-only guard.
  let recapture := Internal.attemptWithDisposition third #[] (together.rethrow owner)
  for action in [recapture, other.withFailureReporting #[] "sink" .flush recapture] do
    let some relayed ← action | fail "lost the temporarily shared failure"
    let observed := other.withFailureReporting #[] "sink" .flush (relayed.rethrow third)
    expectError observed "failed" "recaptured report-only replay"
    expectEq (← reports.swap #[]) #[] "recapture lost report ownership after separation"

  -- Only the forwarding callback sees the report before the link expires.
  let some forwarded ← Internal.attemptWithDisposition third #[] (owner.withForwardedSuppression bare do
      linked.withOperationGuards (other.report flushing)
      fail "failed") | fail "lost the forwarded report"
  expectEq (← reports.swap #[]) #[flushing] "original report in a forwarding callback"
  let observed := other.withFailureReporting #[] "sink" .flush (forwarded.rethrow third)
  expectError observed "failed" "forwarded report after separation"
  expectEq (← reports.swap #[]) #[] "the expired link lost the forwarded report"

  -- The report belongs to both guards, but only owner claimed suppression.
  -- Deduplicating on other must leave owner's earlier decision intact.
  let some failure ← Internal.attemptWithDisposition owner #[] (do
      linked.withOperationGuards (other.report flushing)
      owner.withDiagnosticsSuppressed (pure ())
      fail "failed") | fail "lost the suppressed owner's failure"
  expectEq (← reports.swap #[]) #[flushing] "report before owner suppression"
  let observed := owner.withFailureReporting #[] "outer" .append <|
    other.withFailureReporting #[] "sink" .flush (failure.rethrow owner)
  expectError observed "failed" "suppressed owner after peer deduplication"
  expectEq (← reports.swap #[]) #[] "the reporting peer erased owner suppression"
  let some (.userError "failed", true) ← owner.attemptObserved #[] <|
      other.withFailureReporting #[] "sink" .flush (failure.rethrow owner)
    | fail "report-only delivery changed the owner's captured decision"
  expectEq (← reports.swap #[]) #[] "the reporting peer repeated its own report"

  -- The hook ends before the outer observer reports. Both writers must
  -- carry the live claim through the inner rethrow to the linked peer.
  let writer := { bare with append := fun _ => fail "failed" }
  for (label, writer) in [("bare", writer), ("guarded", writer.withDiagnosticGuards owner)] do
    for capture in [false, true] do
      let start ← Gate.new
      let hook ← Gate.new
      let busy := { other with diagnostic := fun _ => hook.enter }
      let task ← IO.asTask (start.enter *> busy.report diagnostic) .dedicated
      let write := do
        try writer.append (event "probe")
        finally start.release *> hook.waitEntered
      let observed := linked.withOperationGuards <|
        other.withFailureReporting #[] "outer" .append do
          -- The write's probe predates the hook. In both paths the outer
          -- observer sees the failure after the hook has ended.
          let failure? ← try
            if capture then
              Internal.attemptWithDisposition owner #[writer] write (some ("inner", .append))
            else
              owner.withFailureReporting #[writer] "inner" .append write
              pure none
          finally
            hook.release
            waitTask task
          let some failure := failure? | fail "lost the write failure"
          failure.rethrow owner
      expectError observed "failed" s!"{label} writer with a linked hook (capture={capture})"
      expectEq (← reports.swap #[]) #[] s!"{label} writer lost the linked hook (capture={capture})"

  -- Only the auxiliary probe sees the report. Forwarding the cached throw
  -- through a guarded callback must preserve the original reporting guard.
  let some auxiliary ← owner.withFailureReporting #[] "aux" .close <|
      linked.withOperationGuards <| Internal.attemptWithDisposition third #[] (do
        other.report flushing
        fail "failed") | fail "lost the auxiliary shared report"
  expectEq (← reports.swap #[]) #[flushing] "original auxiliary shared report"
  let observed := other.withFailureReporting #[] "sink" .flush <|
    third.withForwardedSuppression bare (auxiliary.rethrow third)
  expectError observed "failed" "forwarded auxiliary replay"
  expectEq (← reports.swap #[]) #[] "forwarding lost the auxiliary guard's report"

  let replay := auxiliary.rethrow third
  let atomic := bare.withTerminalBatch fun _ => replay
  let sequential := { bare with close := replay }
  for (label, action) in [
      ("direct", replay), ("forwarded", third.withForwardedSuppression bare replay),
      ("reporting", third.withFailureReporting #[] "middle" .flush replay),
      ("bare atomic", atomic.closeAfter #[]), ("bare sequential", sequential.closeAfter #[])] do
    let some relayed ← Internal.attemptWithDisposition third #[] action
      | fail s!"{label} lost the relayed auxiliary failure"
    let observed := other.withFailureReporting #[] "sink" .flush (relayed.rethrow third)
    expectError observed "failed" s!"{label} recaptured auxiliary replay"
    expectEq (← reports.swap #[]) #[] s!"{label} recapture lost the auxiliary guard's report"
  let some fresh ← Internal.attemptWithDisposition third #[] (do
      discard (auxiliary.rethrow third).toBaseIO
      third.rethrowObserved (.userError "failed", false)) | fail "lost the fresh failure"
  let observed := other.withFailureReporting #[] "sink" .flush (fresh.rethrow third)
  expectError observed "failed" "superseded auxiliary report"
  expectEq (← reports.swap #[]) #[flushing] "a discarded report silenced a fresh failure"

  -- A reporting fallback can also reconnect in just one direction.
  let fallback := { fallback with diagnostic := owner.diagnostic }
  let view ← owner.activateFor (bare.withDiagnosticGuards fallback)
  let some reported ← Internal.attemptWithDisposition owner #[] (view.withOperationGuards do
      fallback.report flushing
      fail "failed") | fail "lost the fallback report"
  expectEq (← reports.swap #[]) #[flushing] "original fallback report"
  let observed := fallback.withFailureReporting #[] "sink" .flush <|
    view.withOperationGuards (reported.rethrow owner)
  expectError observed "failed" "reconnected fallback replay"
  expectEq (← reports.get) #[] "the reconnected fallback repeated its report"
  expectNoLinks "explicit lifecycle reports retained a view"

private def testRuntimeReportsLifecycleFailuresOnce : IO Unit := do
  let flushDiagnostics ← IO.mkRef ([] : List Diagnostic)
  let flushCalls ← IO.mkRef 0
  let flushSpec := (AppenderSpec.custom "runtime-flush-failure" (fun _ => pure {
    append := fun _ => pure ()
    flush := do
      let count ← flushCalls.get
      flushCalls.set (count + 1)
      if count == 0 then throw (IO.userError "runtime flush failed")
  })).async
  let flushRuntime ← ({
    appenders := #[flushSpec]
    services := {
      diagnostic := fun diagnostic => flushDiagnostics.modify (· ++ [diagnostic])
    }
  } : Loggers.LogConfig).start
  expectError flushRuntime.flush "runtime flush failed" "runtime async flush failure"
  match ← flushDiagnostics.get with
  | [diagnostic] => expectEq diagnostic.operation .flush "runtime flush diagnostic"
  | diagnostics => fail s!"runtime flush diagnostics: expected one, got {diagnostics.length}"
  flushRuntime.close
  expectEq (← flushDiagnostics.get).length 1 "runtime flush diagnostic count after close"

  let closeDiagnostics ← IO.mkRef ([] : List Diagnostic)
  let closeSpec := (AppenderSpec.custom "runtime-close-failure" (fun _ => pure {
    append := fun _ => pure ()
    close := throw (IO.userError "runtime close failed")
  })).async
  let closeRuntime ← ({
    appenders := #[closeSpec]
    services := {
      diagnostic := fun diagnostic => closeDiagnostics.modify (· ++ [diagnostic])
    }
  } : Loggers.LogConfig).start
  expectError closeRuntime.close "runtime close failed" "runtime async close failure"
  expectError closeRuntime.close "runtime close failed" "repeated runtime async close failure"
  match ← closeDiagnostics.get with
  | [diagnostic] => expectEq diagnostic.operation .close "runtime close diagnostic"
  | diagnostics => fail s!"runtime close diagnostics: expected one, got {diagnostics.length}"

  let callbacks ← IO.mkRef (#[] : Array String)
  let inner : RuntimeServices := { diagnostic := fun d => callbacks.modify (·.push d.message) }
  let outer ← inner.activate
  let guarded (spec : AppenderSpec) :=
    spec.mapStarted fun _ child => pure (child.withDiagnosticGuards inner)
  let start (spec : AppenderSpec) :=
    ({ appenders := #[guarded spec], services := outer } : Loggers.LogConfig).start
  let checkFailure (action : IO Unit) (expected : String) := inner.withDiagnosticsSuppressed do
    match ← action.toBaseIO with
    | .ok () => fail s!"expected failure: {expected}"
    | .error (.userError message) => expectEq message expected "original lifecycle error"
    | .error error => fail s!"unexpected lifecycle error: {error}"
    expectEq (← callbacks.get) #[] s!"suppressed diagnostics for {expected}"

  flushCalls.set 0
  let flushing ← start flushSpec
  try
    checkFailure flushing.flush "runtime flush failed"
  finally
    flushing.close
  let closing ← start closeSpec
  checkFailure closing.close "runtime close failed"

  -- The runtime invokes quiesce before closing the child and replays its failure.
  let base := AppenderSpec.custom "runtime-quiesce-failure" fun _ =>
    pure { append := fun _ => pure () }
  let quiescing ← start <| base.mapStarted fun _ child =>
    pure { child with quiesce := fail "runtime quiesce failed" }
  checkFailure quiescing.close "runtime quiesce failed"

  -- Secondary cleanup failures must preserve both kinds of primary error.
  let config : Loggers.LogConfig := { appenders := #[guarded closeSpec], services := outer }
  let action : Logger [] Unit := fun _ => fail "application failed"
  checkFailure (Loggers.Runtime.run config action) "application failed"
  let broken := (guarded closeSpec).mapStarted fun services _ => do
    services.report { component := "decorator", operation := .startup, message := "starting" }
    fail "decoration failed"
  checkFailure (discard <| broken.start outer) "decoration failed"
  let config : Loggers.LogConfig := { appenders := #[broken], services := outer }
  checkFailure (discard <| config.start) "decoration failed"
  expectError (discard <| broken.start outer) "decoration failed" "later startup cleanup"
  expectEq (← callbacks.get) #["starting", "runtime close failed"]
    "construction and cleanup report after suppression ends"

private def testAppenderDecoration : IO Unit := do
  let capture ← Capture.new
  let spec := (AppenderSpec.custom "decorated" fun _ => pure {
    append := capture.append
  }).async { capacity := 2 }
  let appender ← spec.start {}
  appender.append (event "decorated")
  appender.flush
  appender.close
  expectEq (← messages capture) #["decorated"] "appender-spec decoration"

def runAll : IO Unit := do
  testCapacityValidation
  testDiagnosticLinkRetirement
  testSpecLinkRetirement
  testDropNewest
  testDropOldest
  testDropOldestRespectsFlushFence
  testLargeFencedEviction
  testBlockingAdmission
  testCloseFencesAndWakes
  testDirectQuiesceFence
  testCloseAwaitsChildQuiescence
  testConcurrentQuiescenceIsShared
  testQuiescenceFailureIsReplayed
  testFlushBarrier
  testFlushFailureIsolation
  testChildFailureIsolation
  testSuppressedAppendReplay
  testAsyncDiagnosticGuard
  testDirectDiagnosticGuard
  testCrossThreadDiagnosticGuard
  testPostRouteDiagnosticGuard
  testReverseDiagnosticGuard true
  testReverseDiagnosticGuard false
  testSharedRouteDiagnosticGuard
  testMidRouteDiagnosticGuard
  testBlockedAdmissionDiagnosticGuard
  testConcurrentLinkedReports
  testTerminalDiagnosticGuard true
  testTerminalDiagnosticGuard false
  testDirectGuardedCallbacks
  testChildSuppressionSnapshot
  testLayeredSuppressionSnapshot
  testIndependentTreeIsolation
  testNestedDiagnosticGuards true true
  testNestedDiagnosticGuards true false
  testNestedDiagnosticGuards false true
  testNestedDiagnosticGuards false false
  testAsyncFallbackGuard
  testMappedFallbackGuard
  testDirectFallbackAdmission
  testSubmittingFallbackView
  testQueuedLifecycleGuards
  testForwardedDiagnosticGuards
  testActivatedDiagnosticGuards
  testConcurrentDiagnosticIsolation
  testConcurrentCloseAndExactJoin
  testFilteredChildCloseOverride
  testReplacedWorkerCallbacks
  testEmptyTerminalHook
  testNestedBlockingCloseProgress
  testSupervisedWorkerFailure
  testWorkerFailureWaiter
  testNestedWorkerFailureWaiter false
  testNestedWorkerFailureWaiter true
  testTerminalHookSnapshot
  testCustomTerminalContext
  testInheritedTerminalHook false
  testInheritedTerminalHook true
  testWorkerFailureFallback
  testSuppressorFailureFallback
  testStartupCleanupFallback
  testStartupCleanupEntrySuppression
  testStartupAndCleanupDiagnostics
  testLifecycleFallback
  testPartialStartupGuards
  testFailedCloseResult
  testMidFlushSuppression
  testGatedMidFlush
  testLifecycleObserverIsolation
  testHookObserverScope
  testDeferredExplicitSuppression
  testStartupObserverScope
  testAsyncQuiescenceDiagnostics
  testCachedQuiescenceObservers
  testReplayThroughReportingAndCleanup
  testDecoratedQuiescenceDiagnostics false
  testDecoratedQuiescenceDiagnostics true
  testNestedCachedQuiescence
  testExactErrorReplay
  testSameMessageReplay
  testConcurrentReplayIsolation
  testSameErrorShutdownSteps
  testFilteredSuppressorReplay
  testSerializedCloseReplay
  testDirectSerializedSuppression
  testGuardedLifecycleSuppression
  testSerializedCloseSuppression true
  testSerializedCloseSuppression false
  testSerializedShutdownSteps
  testSerializedFallbackWrites
  testRoutedFallbackSibling
  testConcurrentFallbackRuntimes
  testSerializedFallbackClose
  testForwardedFallback
  testBareSiblingViews
  testDirectDecoratorAppend
  testDirectDecoratorRejection
  testNestedGuardedReplay
  testSerializedReplayParticipants
  testSequentialTerminalReplay
  testBareCloseAfterReplay
  testLatestShutdownReplay
  testCachedExplicitReportIsolation
  testFreshGuardedRejection
  testBareCloseSupersedesReplay
  testFreshBareFilterFailure
  testBareFilterExplicitReport
  testBareTerminalExplicitReports
  testPendingFilteredReplay
  testExplicitReportScope
  testDiscardedCallbackReplay
  testRunCleanupReplay
  testDirectFallbackFailure
  testRuntimeLifecycleSuppression
  testRuntimeSuppressedReplay
  testOverlappingReplays
  testSynthesizedReplayPeers
  testFreshForwardedParticipants
  testSingleFrameDelivery
  testLifecycleExplicitReports
  testRuntimeReportsLifecycleFailuresOnce
  testAppenderDecoration
  expectNoLinks "async appender suite leaked diagnostic links"
  expect (← Internal.diagnosticObserversEmpty) "async appender suite leaked failure observers"

end Test.AsyncAppender

def main : IO Unit :=
  Test.AsyncAppender.runAll
