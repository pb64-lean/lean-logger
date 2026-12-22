import Errata.Assertions
import Errata.Runner
import Loggers.OpenTelemetry
import OpenTelemetry.Export.Otlp.Logs
import Std.Sync.Mutex

open Errata

private def testWire : Errata.Test := do
  let c ← assertSome (Loggers.Correlation.fromHex?
    "00112233445566778899aabbccddeeff" "fedcba9876543210" "e7")
  let output ← Std.Mutex.new (#[] : Array OpenTelemetry.Logs.Event)
  let destination : OpenTelemetry.Logs.Logger :=
    ⟨fun record => output.atomically (modify (·.push record))⟩
  let sink := Loggers.OpenTelemetry.appender destination
    (promoteAttributes := ["region", "worker", "worker_id", "details", "field_only"])
  Loggers.run { now := pure 0, appenders := #[sink.async { capacity := 2 }] } do
    Loggers.withCorrelation c do
      Loggers.pushNew "region" "west" do
        Loggers.pushNew "worker" "primary" do
          Loggers.pushNew "worker_id" "w-1" do
            Loggers.pushNew "details" (Loggers.LogValue.obj #[("region", .str "nested")]) do
              log! .info "processed 🦊"
                (fields := fields! ["region" := "untrusted", "field_only" := "extra"])
    log! .info "outside"

  let records ← output.atomically get
  let .ok bytes := OpenTelemetry.Export.Otlp.Logs.encodeBatch { records }
    | fail "checked OTLP encoder rejected the batch"
  let .ok request := opentelemetry.proto.collector.logs.v1.ExportLogsServiceRequest.decode bytes
    | fail "OTLP request did not decode"
  let #[resource] := request.resource_logs | fail "expected one resource"
  let #[scope] := resource.scope_logs | fail "expected one logger scope"
  let #[record, outside] := scope.log_records | fail "expected two log records"
  assertTrue (record.trace_id == c.traceId && record.span_id == c.spanId)
  assertBEq 0xe7 record.flags
  assertBEq #["code.namespace", "code.function.name", "region", "worker", "worker_id"]
    (record.attributes.map (·.key))
  let values := record.attributes.filterMap fun attr => do
    let some (.string_value text) := (← attr.value).value | none
    return text
  assertBEq #["west", "primary", "w-1"] (values.extract 2 values.size)
  let some (.string_value body) := record.body.bind (·.value) | fail "expected a JSON string"
  assertContains r#""message":"processed 🦊""# body
  assertContains r#""details":{"region":"nested"}"# body
  assertContains r#""fields":{"region":"untrusted","field_only":"extra"}"# body
  assertTrue (outside.trace_id.isEmpty && outside.span_id.isEmpty && outside.flags == 0)
  assertBEq #["code.namespace", "code.function.name"] (outside.attributes.map (·.key))

def main (args : List String) : IO UInt32 :=
  Errata.runMain { run := "bazel test //:otel_wire_test", runner := "otel_wire_test" }
    #[.of "lean-logger" "WireTest" "asyncRoundTrip" here% testWire] args
