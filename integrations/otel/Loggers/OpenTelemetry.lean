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

private def promotionKeys (keys : List String) : List String :=
  let reserved := ["code.namespace", "code.function.name", "trace_id", "span_id", "trace_flags"]
  keys.eraseDups.filter fun key => isValidStructuredKey key && !reserved.contains key

-- Select only explicit, flat context values. In a hand-built event the last
-- binding wins, even if that value is ineligible for promotion.
private def promoted (context : List (String × LogValue)) (keys : List String) : Array Attribute :=
  if keys.isEmpty then #[] else
    let latest := context.reverse
    (keys.filterMap fun key => do
      let val ← latest.lookup key
      match val with
      | .str _ | .bool _ | .nat _ | .int _ => some ⟨key, value val⟩
      | .float f => if f.isFinite then some ⟨key, .double f⟩ else none
      | .null | .arr _ | .obj _ => none).toArray

private def convert (entry : LogEvent) (contextOf : LogEvent → Context)
    (keys : List String) : Logs.Event :=
  let nanoseconds := entry.timestamp.toNanosecondsSinceUnixEpoch.val
  let record : Logs.Event := {
    timeUnixNano := if 0 ≤ nanoseconds && nanoseconds < 2^64 then nanoseconds.toNat.toUInt64 else 0
    severityNumber := severity entry.level
    severityText := entry.level.toUpperString
    scope := { name := entry.logger }
    body := some (.string (Format.json entry))
    attributes := #[
      .string "code.namespace" entry.provenance.module.toString,
      .string "code.function.name" entry.provenance.declaration.toString
    ] ++ promoted entry.context keys
  }
  match entry.correlation? with
  | none => (contextOf entry).correlate record
  | some c => { record with traceId := c.traceId, spanId := c.spanId, flags := c.traceFlags.toUInt32 }

/-- Keep the complete structured event in the JSON body. Only named scalar
context bindings may join the source attributes. Captured correlation takes
precedence over a supplied fallback context. -/
def event (entry : LogEvent) (context : Context := {})
    (promoteAttributes : List String := []) : Logs.Event :=
  convert entry (fun _ => context) (promotionKeys promoteAttributes)

/-- The appender borrows the destination. Closing it flushes without closing the
shared OTel provider or channel. Emit failures are isolated and flush errors propagate.
`contextOf` runs only for uncorrelated events. Promote only application-controlled keys. -/
def appender (destination : Logs.Logger) (contextOf : LogEvent → Context := fun _ => {})
    (flush : IO Unit := pure ()) (promoteAttributes : List String := []) : Runtime.AppenderSpec :=
  let keys := promotionKeys promoteAttributes
  let logger := destination.failureIsolated
  Runtime.AppenderSpec.custom "opentelemetry" fun _ => pure {
    append := fun entry => logger.emit (convert entry contextOf keys)
    flush
  }

end Loggers.OpenTelemetry
