import Loggers.OpenTelemetry
import Std.Sync.Mutex

open Loggers.OpenTelemetry

private def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw (IO.userError detail)

private def entry : Loggers.LogEvent := {
  timestamp := Std.Time.Timestamp.ofNanosecondsSinceUnixEpoch 123
  level := .warn
  logger := "consumer"
  provenance := { declaration := `handler, module := `Service, file? := some "Service.lean" }
  message := "message"
  context := [("answer", .str "ambient")]
  fields := [("answer", .nat 42), ("answer", .nat 43)]
  cause := some {
    summary := "outer"
    detail := some (.obj #[("key", .nat 1), ("", .null), ("other", .bool true), ("key", .nat 2)])
    inner := some { summary := "inner" }
  }
}

private def testValues : IO Unit := do
  check (value (.int (-(2^63))) == .int (-9223372036854775808)) "int64 minimum"
  check (value (.nat (2^63 - 1)) == .int 9223372036854775807) "int64 maximum"
  check (value (.int (-(2^63) - 1)) == .string "-9223372036854775809") "negative overflow"
  check (value (.nat (2^63)) == .string "9223372036854775808") "positive overflow"
  check (value (.nat (2^64)) == .string "18446744073709551616") "integer precision"
  check (value (.arr #[.null, .float 1.5, .float (0 / 0), .float (1 / 0), .float (-1 / 0)]) ==
    .array #[.empty, .double 1.5, .empty, .empty, .empty]) "array and nonfinite values"

private def testTimestamps : IO Unit := do
  let atTime (ns : Int) := (event { entry with
    timestamp := Std.Time.Timestamp.ofNanosecondsSinceUnixEpoch (.ofInt ns) }).timeUnixNano
  check (atTime (-1) == 0) "pre-epoch timestamp"
  check (atTime (2^64 - 1) == 18446744073709551615) "uint64 timestamp limit"
  check (atTime (2^64 + 1) == 0) "overflowing timestamp wrapped to a different instant"

private def testAppender : IO Unit := do
  let output ← Std.Mutex.new (#[] : Array OpenTelemetry.Logs.Event)
  let flushes ← Std.Mutex.new (0 : Nat)
  let some span := OpenTelemetry.SpanContext.parse?
      "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01"
    | throw (IO.userError "invalid test traceparent")
  let context := OpenTelemetry.Context.root.withSpan span
  let spec := appender
    ⟨fun record => output.atomically (modify (·.push record))⟩
    (fun logged => if logged.level == .warn then context else .root)
    (flushes.atomically (modify (· + 1)))
  let started ← spec.start {}
  started.append entry
  started.append { entry with level := .info }
  started.close
  started.close
  let #[result, untraced] ← output.atomically get | throw (IO.userError "expected two events")
  check (result.timeUnixNano == 123 && result.severityNumber == .warn &&
    result.severityText == "WARN" && result.scope.name == "consumer" &&
    result.body == some (.string "message")) "event metadata"
  check (result.traceId == span.traceId && result.spanId == span.spanId && result.flags == 1)
    "trace correlation"
  check (untraced.traceId.isEmpty && untraced.spanId.isEmpty && untraced.flags == 0)
    "trace context leaked across events"
  check (result.attributes == #[
    .string "code.namespace" "Service",
    .string "code.function.name" "handler",
    .kvlist "log.context" #[.string "answer" "ambient"],
    .kvlist "log.fields" #[.int "answer" 43],
    .kvlist "exception" #[
      .string "summary" "outer",
      .kvlist "detail" #[.bool "other" true, .int "key" 2],
      .kvlist "inner" #[.string "summary" "inner"]
    ]
  ]) "structured attributes, last-wins keys and source path omission"
  check ((← flushes.atomically get) == 1) "borrowed provider flush"

private def testFailures : IO Unit := do
  let attempts ← IO.mkRef 0
  let destination : OpenTelemetry.Logs.Logger := ⟨fun _ => do
    attempts.modify (· + 1)
    throw (IO.userError "emit failed")⟩
  let failedEmit ← (appender destination).start {}
  failedEmit.append entry
  check ((← attempts.get) == 1) "failed emit was never attempted"
  failedEmit.close

  let failedFlush ← (appender destination (flush := throw (IO.userError "flush failed"))).start {}
  failedFlush.append entry
  check ((← attempts.get) == 2) "expected one emit attempt per appender"
  match ← failedFlush.close.toBaseIO with
  | .error error => check (toString error == "flush failed") "unexpected close failure"
  | .ok () => throw (IO.userError "close hid a flush failure")

def main : IO Unit := do
  testValues
  testAppender
  testFailures
  testTimestamps
  IO.println "lean-logger OpenTelemetry integration passed"
