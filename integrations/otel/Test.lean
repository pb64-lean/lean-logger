import Errata.Assertions
import Errata.Runner
import Loggers.OpenTelemetry
import Std.Sync.Mutex

open Errata Loggers.OpenTelemetry

private def entry : Loggers.LogEvent := {
  timestamp := Std.Time.Timestamp.ofNanosecondsSinceUnixEpoch 123
  level := .warn
  logger := "consumer"
  provenance := { declaration := `handler, module := `Service, file? := some "Service.lean" }
  message := "message"
  context := [("answer", .str "ambient")]
  fields := [("answer", .nat 43)]
  cause := some {
    summary := "outer"
    detail := some (.obj #[("key", .nat 2), ("other", .bool true)])
    inner := some { summary := "inner" }
  }
}

private def sourceAttributes : Array OpenTelemetry.Attribute := #[
  .string "code.namespace" "Service",
  .string "code.function.name" "handler"
]

private def testValues : Errata.Test := do
  assertTrue (value (.int (-(2^63))) == .int (-9223372036854775808)) "int64 minimum"
  assertTrue (value (.nat (2^63 - 1)) == .int 9223372036854775807) "int64 maximum"
  assertTrue (value (.int (-(2^63) - 1)) == .string "-9223372036854775809") "negative overflow"
  assertTrue (value (.nat (2^63)) == .string "9223372036854775808") "positive overflow"
  assertTrue (value (.nat (2^64)) == .string "18446744073709551616") "integer precision"
  assertTrue (value (.arr #[.null, .float 1.5, .float (0 / 0), .float (1 / 0), .float (-1 / 0)]) ==
    .array #[.empty, .double 1.5, .empty, .empty, .empty]) "array and nonfinite values"
  assertTrue (value (.obj #[("key", .nat 1), ("", .null), ("other", .bool true), ("key", .nat 2)]) ==
    .kvlist #[.bool "other" true, .int "key" 2]) "last occurrence wins"

private def testTimestamps : Errata.Test := do
  let atTime (ns : Int) := (event { entry with
    timestamp := Std.Time.Timestamp.ofNanosecondsSinceUnixEpoch (.ofInt ns) }).timeUnixNano
  assertBEq 0 (atTime (-1))
  assertBEq 18446744073709551615 (atTime (2^64 - 1))
  assertBEq 0 (atTime (2^64 + 1))

private def testAppender : Errata.Test := do
  let output ← Std.Mutex.new (#[] : Array OpenTelemetry.Logs.Event)
  let flushes ← Std.Mutex.new (0 : Nat)
  let span ← assertSome (OpenTelemetry.SpanContext.parse?
    "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01")
  let context := OpenTelemetry.Context.root.withSpan span
  let spec := appender
    ⟨fun record => output.atomically (modify (·.push record))⟩
    (fun logged => if logged.level == .warn then context else .root)
    (flushes.atomically (modify (· + 1)))
  let started ← spec.start {}
  let c ← assertSome (Loggers.Correlation.fromHex?
    "00112233445566778899aabbccddeeff" "0000000000000001" "00")
  let correlated := { entry with correlation? := some c }
  started.append entry
  started.append correlated
  started.append { entry with level := .info }
  started.close
  started.close
  let #[record, captured, untraced] ← output.atomically get | fail "expected three events"
  assertTrue (record.timeUnixNano == 123 && record.severityNumber == .warn &&
    record.severityText == "WARN" && record.scope.name == "consumer") "event metadata"
  assertTrue (record.traceId == span.traceId && record.spanId == span.spanId && record.flags == 1)
    "fallback trace correlation"
  assertTrue (captured.traceId == c.traceId && captured.spanId == c.spanId && captured.flags == 0)
    "captured correlation must replace the entire fallback, including flags"
  assertTrue (captured == event correlated context) "appender and direct conversion disagree"
  assertTrue (untraced.traceId.isEmpty && untraced.spanId.isEmpty && untraced.flags == 0)
    "trace context leaked across events"
  assertTrue (record.attributes == sourceAttributes) "implicit promotion"
  let some (.string body) := record.body | fail "missing JSON body"
  assertBEq (Loggers.Format.json entry) body
  assertContains r#""inner":{"summary":"inner""# body
  assertNotContains "Service.lean" body
  assertBEq 1 (← flushes.atomically get)

private def testPromotion : Errata.Test := do
  let input := { entry with
    context := [
      ("region", .str "west"), ("active", .bool true), ("attempt", .nat 3),
      ("offset", .int (-2)), ("duration", .float 1.25), ("big", .nat (2^64)),
      ("unspecified", .str "local"), ("object", .obj #[("region", .str "nested")]),
      ("items", .arr #[.nat 1]), ("missing", .null), ("nan", .float (0 / 0)),
      ("infinity", .float (1 / 0)), ("code.namespace", .str "spoof"),
      ("code.function.name", .str "spoof"), ("trace_id", .str "spoof"),
      ("span_id", .str "spoof"), ("trace_flags", .str "ff")]
    fields := [("region", .str "spoof"), ("field_only", .str "data")]
  }
  let record := event input (promoteAttributes := [
    "active", "region", "attempt", "offset", "big", "duration", "region",
    "object", "object.region", "items", "missing", "nan", "infinity", "absent",
    "field_only", "code.namespace", "code.function.name", "trace_id", "span_id", "trace_flags"])
  assertTrue (record.attributes == sourceAttributes ++ #[
    .bool "active" true, .string "region" "west", .int "attempt" 3, .int "offset" (-2),
    .string "big" "18446744073709551616", .double "duration" 1.25
  ]) "only the selected scalar context bindings should be promoted once, in projection order"
  let some (.string body) := record.body | fail "missing JSON body"
  assertBEq (Loggers.Format.json input) body
  assertContains r#""fields":{"region":"spoof","field_only":"data"}"# body
  assertContains r#""object":{"region":"nested"}"# body
  assertTrue (record.traceId.isEmpty && record.spanId.isEmpty && record.flags == 0)
  let duplicate := { entry with context := [
    ("x", .str "first"), ("y", .str "old"), ("x", .str "last"), ("y", .obj #[]),
    ("", .str "empty"), ("bad key", .str "invalid")] }
  let selected := event duplicate (promoteAttributes := ["x", "y", "", "bad key"])
  assertTrue (selected.attributes == sourceAttributes.push (.string "x" "last"))

private def testFailures : Errata.Test := do
  let attempts ← IO.mkRef 0
  let destination : OpenTelemetry.Logs.Logger := ⟨fun _ => do
    attempts.modify (· + 1)
    throw (IO.userError "emit failed")⟩
  let failedEmit ← (appender destination).start {}
  failedEmit.append entry
  assertBEq 1 (← attempts.get)
  failedEmit.close
  let failedFlush ← (appender destination (flush := throw (IO.userError "flush failed"))).start {}
  failedFlush.append entry
  assertBEq 2 (← attempts.get)
  assertThrowsIO failedFlush.close (fun error => toString error == "flush failed")

def main (args : List String) : IO UInt32 :=
  Errata.runMain { run := "bazel test //:otel_test", runner := "otel_test" }
    #[.of "lean-logger" "Test" "values" here% testValues,
      .of "lean-logger" "Test" "timestamps" here% testTimestamps,
      .of "lean-logger" "Test" "appender" here% testAppender,
      .of "lean-logger" "Test" "promotion" here% testPromotion,
      .of "lean-logger" "Test" "failures" here% testFailures] args
