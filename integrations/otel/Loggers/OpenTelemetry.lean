import Loggers
import OpenTelemetry.Context
import Std.Data.HashSet

namespace Loggers.OpenTelemetry

open _root_.OpenTelemetry

private instance : Inhabited AttributeValue := ⟨.empty⟩

private def integer (value : Int) : AttributeValue :=
  if -(2^63 : Int) ≤ value && value < 2^63 then .int value.toInt64
  else .string (toString value)

mutual
  /-- Preserve arbitrary-precision integers exactly when they exceed OTLP int64. -/
  partial def value : LogValue → AttributeValue
    | .null => .empty
    | .str text => .string text
    | .int number => integer number
    | .nat number => integer number
    | .float number => if number.isNaN || number.isInf then .empty else .double number
    | .bool flag => .bool flag
    | .arr entries => .array (entries.map value)
    | .obj entries => .kvlist (bindings entries)

  /-- Keep the last occurrence of each nonempty key, in last-occurrence order. -/
  partial def bindings (entries : Array (String × LogValue)) : Array Attribute := Id.run do
    let mut seen : Std.HashSet String := {}
    let mut output := #[]
    for (key, val) in entries.reverse do
      unless key.isEmpty || seen.contains key do
        seen := seen.insert key
        output := output.push ({ key, value := value val } : Attribute)
    return output.reverse
end

private def severity : Level → Logs.SeverityNumber
  | .trace => .trace | .debug => .debug | .info => .info | .warn => .warn | .error => .error

private partial def causeValue (cause : Cause) : AttributeValue :=
  .kvlist (#[.string "summary" cause.summary] ++
    (cause.detail.map (fun detail => #[⟨"detail", value detail⟩])).getD #[] ++
    (cause.inner.map (fun inner => #[⟨"inner", causeValue inner⟩])).getD #[])

/-- Convert a strict event with explicit trace context and omit physical source
paths. Use OTLP's unset timestamp for instants outside the unsigned range. -/
def event (entry : LogEvent) (context : Context := {}) : Logs.Event :=
  let nanoseconds := entry.timestamp.toNanosecondsSinceUnixEpoch.val
  context.correlate {
    timeUnixNano := if 0 ≤ nanoseconds && nanoseconds < 2^64 then nanoseconds.toNat.toUInt64 else 0
    severityNumber := severity entry.level
    severityText := entry.level.toUpperString
    scope := { name := entry.logger }
    body := some (.string entry.message)
    attributes := #[
      .string "code.namespace" entry.provenance.module.toString,
      .string "code.function.name" entry.provenance.declaration.toString,
      .kvlist "log.context" (bindings entry.context.toArray),
      .kvlist "log.fields" (bindings entry.fields.toArray)
    ] ++ (entry.cause.map (fun cause => #[⟨"exception", causeValue cause⟩])).getD #[]
  }

/-- The appender borrows the destination. Closing it flushes without closing the
shared OTel provider or channel. Emit failures are isolated and flush errors propagate. -/
def appender (destination : Logs.Logger) (contextOf : LogEvent → Context := fun _ => {})
    (flush : IO Unit := pure ()) : Runtime.AppenderSpec :=
  Runtime.AppenderSpec.custom "opentelemetry" fun _ => pure {
    append := fun entry => destination.failureIsolated.emit (event entry (contextOf entry))
    flush
  }

end Loggers.OpenTelemetry
