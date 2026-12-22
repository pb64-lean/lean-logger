import Errata.Assertions
import Errata.Runner
import Loggers.Core
import Loggers.Format
import Loggers.Testkit

open Loggers Errata

/--
error: invalid {...} notation, constructor for `Correlation` is marked as private
-/
#guard_msgs in
example (c : Correlation) : Correlation := { c with spanId := .empty }

private def traceHex := "00112233445566778899aabbccddeeff"
private def spanHex := "00000000000000ab"

private def testValidation : Errata.Test := do
  let bytes (n : Nat) (b : UInt8) := (List.replicate n b).toByteArray
  let trace := (bytes 15 0).push 1
  let span := (bytes 7 0).push 2
  let c ← assertSome (Correlation.mk? trace span)
  assertTrue (c.traceId == trace && c.spanId == span)
  assertBEq "00000000000000000000000000000001" c.traceIdHex
  assertBEq "0000000000000002" c.spanIdHex
  assertBEq 1 c.traceFlags
  assertBEq "01" c.traceFlagsHex
  for size in [0, 1, 8, 15, 17, 32] do
    assertNone (Correlation.mk? (bytes size 1) span)
  for size in [0, 1, 7, 9, 16] do
    assertNone (Correlation.mk? trace (bytes size 2))
  assertNone (Correlation.mk? (bytes 16 0) span)
  assertNone (Correlation.mk? trace (bytes 8 0))
  assertNone (Correlation.mk? (bytes 16 0) (bytes 8 0))
  for i in [:256] do
    let flagged ← assertSome (Correlation.mk? trace span i.toUInt8)
    assertBEq 2 flagged.traceFlagsHex.utf8ByteSize
    assertBEq (some flagged)
      (Correlation.fromHex? flagged.traceIdHex flagged.spanIdHex flagged.traceFlagsHex)

private def testHex : Errata.Test := do
  let c ← assertSome (Correlation.fromHex? traceHex.toUpper "00000000000000Ab" "F0")
  assertBEq traceHex c.traceIdHex
  assertBEq spanHex c.spanIdHex
  assertBEq "f0" c.traceFlagsHex
  assertBEq 0xf0 c.traceFlags
  assertBEq 1 (← assertSome (Correlation.fromHex? traceHex spanHex)).traceFlags
  for bad in ["", "00000000000000000000000000000000", traceHex ++ "00",
      "00112233445566778899aabbccddee", "00112233445566778899aabbccddeez0"] do
    assertNone (Correlation.fromHex? bad spanHex)
  for bad in ["", "0000000000000000", "00112233445566", spanHex ++ "00",
      "00000000000000λ", "00000000000000G0", "000000000000000 "] do
    assertNone (Correlation.fromHex? traceHex bad)
  for bad in ["", "0", "0100", "0x", " 1", "g0", "λ"] do
    assertNone (Correlation.fromHex? traceHex spanHex bad)

private def testScopes : Errata.Test := do
  let outer ← assertSome (Correlation.fromHex? traceHex spanHex)
  let inner ← assertSome (Correlation.fromHex? traceHex "0000000000000001" "00")
  let events ← Testkit.Capture.new
  let core : CoreCtx IO := {
    enabled := fun _ _ => pure true
    sink := events.append
    now := pure 0
    close := pure ()
  }
  let (before, nested, restored, afterScope, snapshot) ← runWith (m := IO) core do
    let before ← currentCorrelation?
    let (nested, restored, snapshot) ← withCorrelation outer do
      pushNew "trace_id" "user value" do
        log! .info "outer"
      let nested ← withCorrelation inner do
        withLogger "child" do
          log! .info "inner"
          currentCorrelation?
      let restored ← currentCorrelation?
      try
        withCorrelation inner do
          throw (IO.userError "end inner scope")
      catch _ =>
        log! .info "recovered"
      return (nested, restored, ← capture)
    log! .info "outside"
    return (before, nested, restored, ← currentCorrelation?, snapshot)
  assertNone before
  assertBEq (some inner) nested
  assertBEq (some outer) restored
  assertNone afterScope
  let task ← snapshot.concurrently do
    pushNew "request" "r" do
      hideMDC "request" do
        clearMDC do log! .info "captured"
  let .ok () ← IO.wait task | fail "snapshot task failed"
  let logged ← events.events
  assertBEq #[some outer, some inner, some outer, none, some outer] (logged.map (·.correlation?))
  assertBEq #[[("trace_id", .str "user value")], [], [], [], []] (logged.map (·.context))
  assertBEq #["outer", "inner", "recovered", "outside", "captured"] (logged.map (·.message))

private def testPureCarrier : Errata.Test := do
  let c ← assertSome (Correlation.fromHex? traceHex spanHex)
  let core : CoreCtx (StateM (List LogEvent)) := {
    enabled := fun _ _ => pure true
    sink := fun record => modify (record :: ·)
    now := pure 0
    close := pure ()
  }
  let program : LoggerT [] (StateM (List LogEvent)) (Option Correlation) :=
    pushNew "id" "original" do
      withCorrelation c do
        rebindMDC "id" "rebound" do
          logErr! .error "failure" "error event"
          currentCorrelation?
  let (seen, emitted) := runWith core program []
  assertBEq (some c) seen
  let [record] := emitted | fail "expected exactly one event"
  assertBEq (some c) record.correlation?
  assertBEq [("id", .str "rebound")] record.context
  assertBEq (some "failure") (record.cause.map (·.summary))

private def testJson : Errata.Test := do
  let entry : LogEvent := {
    timestamp := 0
    level := .info
    logger := "example"
    provenance := { declaration := `run, module := `App }
    message := "hello λ"
    context := [("trace_id", .str "context")]
    fields := [("span_id", .str "field")]
  }
  let original :=
    r#"{"timestamp":"1970-01-01T00:00:00.000000000Z","level":"INFO","logger":"example","# ++
    r#""provenance":{"declaration":"run","module":"App","line":null,"column":null},"# ++
    r#""message":"hello λ","cause":null,"context":{"trace_id":"context"},"fields":{"span_id":"field"}"#
  assertTrue ((Format.json entry).toUTF8 == (original ++ "}").toUTF8) "uncorrelated JSON changed"
  assertTrue (Format.jsonBytes entry == (original ++ "}\n").toUTF8) "uncorrelated JSON Lines changed"
  let c ← assertSome (Correlation.fromHex? traceHex.toUpper spanHex.toUpper "0A")
  let correlated := { entry with correlation? := some c }
  let expected := original ++ r#","trace_id":"00112233445566778899aabbccddeeff","# ++
    r#""span_id":"00000000000000ab","trace_flags":"0a"}"#
  assertBEq expected (Format.json correlated)
  assertTrue (Format.jsonBytes correlated == (expected ++ "\n").toUTF8)
  assertBEq (Format.compactText entry) (Format.compactText correlated)

def main (args : List String) : IO UInt32 :=
  Errata.runMain { run := "bazel test //lean/Test:correlation_test", runner := "correlation_test" }
    #[.of "lean-logger" "CorrelationTest" "validation" here% testValidation,
      .of "lean-logger" "CorrelationTest" "hex" here% testHex,
      .of "lean-logger" "CorrelationTest" "scopes" here% testScopes,
      .of "lean-logger" "CorrelationTest" "pureCarrier" here% testPureCarrier,
      .of "lean-logger" "CorrelationTest" "json" here% testJson] args
