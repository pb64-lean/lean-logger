import CommonUtils.Codecs.Json.String
import CommonUtils.Time.Rfc3339
import Lean.Data.Json.Printer
import Loggers.Core

namespace Loggers

-- Preserve the long escapes \u0008, \u0009 and \u000c in both layouts.
def Internal.jsonString (value : String) : String :=
  if value.any (fun c => c == '\x08' || c == '\t' || c == '\x0c') then
    Lean.Json.renderString value
  else
    CommonUtils.Codecs.Json.String.quote value

namespace Format

open Std.Time

/-- A formatter that turns one strict event into text. -/
abbrev Layout := LogEvent → String

/-- A formatter that turns one strict event into bytes. -/
abbrev Encoder := LogEvent → ByteArray

/-- Encode the exact UTF-8 output of a text layout. -/
def Layout.toEncoder (layout : Layout) : Encoder :=
  fun event => (layout event).toUTF8

/-- Append one platform-independent line feed to a layout. -/
def Layout.withNewline (layout : Layout) : Layout :=
  fun event => layout event ++ "\n"

-- Logging patterns use ISO week boundaries for Y, w, and W, even when the
-- format's locale uses a different first weekday or first week of the year.
private def formatPlainDateTime
    (date : PlainDateTime)
    (format : GenericFormat .any) : String :=
  let rendered := format.formatGeneric fun
    | .G _ => some date.era
    | .y _ => some date.year
    | .u _ => some date.year
    | .Y _ => some date.weekYear
    | .D _ => some (Sigma.mk date.year.isLeap date.dayOfYear)
    | .Q _ | .q _ => some date.quarter
    | .w _ => some date.weekOfYear
    | .W _ => some date.weekOfMonth
    | .M _ | .L _ => some date.month
    | .d _ => some date.day
    | .E _ | .e _ | .c _ => some date.weekday
    | .F _ => some date.alignedWeekOfMonth
    | .H _ => some date.hour
    | .k _ => some date.hour.shiftTo1BasedHour
    | .m _ => some date.minute
    | .n _ => some date.nanosecond
    | .s _ => some date.time.second
    | .a _ => some (HourMarker.ofOrdinal date.hour)
    | .b _ => some (classifyDayPeriod date.hour date.minute date.time.second)
    | .B _ => some (classifyExtendedDayPeriod date.hour date.minute date.time.second)
    | .h _ => some date.hour.toRelative
    | .K _ => some (date.hour.emod 12 (by decide))
    | .S _ => some date.nanosecond
    | .A _ => some date.time.toMilliseconds
    | .N _ => some date.time.toNanoseconds
    | .V _ | .z _ | .v _ => some "UTC"
    | .O _ => some Std.Time.TimeZone.Offset.zero
    | .X _ => some Std.Time.TimeZone.Offset.zero
    | .x _ => some Std.Time.TimeZone.Offset.zero
    | .Z _ => some Std.Time.TimeZone.Offset.zero
  rendered.getD "invalid time"

/-- Render a timestamp with an already parsed date-time specification. -/
def timestampWithFormat
    (timestamp : Timestamp)
    (format : GenericFormat .any) : String :=
  formatPlainDateTime (PlainDateTime.ofWallTime (timestamp.toWallTime TimeZone.Offset.zero)) format

private def utcTimestampFormat : GenericFormat .any :=
  datespec("uuuu-MM-dd'T'HH:mm:ss.SSSSSSSSS")

/-- UTC timestamp spelling used by the built-in deterministic layouts. -/
def timestampUtc (timestamp : Timestamp) : String :=
  let nanos := timestamp.toNanosecondsSinceUnixEpoch.val
  match CommonUtils.Time.Rfc3339.formatUtcNanos (.ofTotalNanos nanos) with
  | some rendered => rendered
  -- RFC 3339 limits years to four digits.
  | none => timestampWithFormat timestamp utcTimestampFormat ++ "Z"

private def spaces (count : Nat) : String :=
  String.ofList (List.replicate count ' ')

/-- Right-pad a string to at least `width` Unicode scalar values. -/
def padRight (value : String) (width : Nat) : String :=
  value ++ spaces (width - value.length)

/-- Left-pad a string to at least `width` Unicode scalar values. -/
def padLeft (value : String) (width : Nat) : String :=
  spaces (width - value.length) ++ value

private def isBareTextChar (char : Char) : Bool :=
  !char.isWhitespace && char != '=' && char != ',' && char != '[' && char != ']' &&
    char != '{' && char != '}' && char != '"' && char != '\\'

private def renderTextString (value : String) : String :=
  if !value.isEmpty && value.toList.all isBareTextChar then
    value
  else
    Internal.jsonString value

/-- Compact, deterministic human-readable rendering of structured data. -/
partial def renderLogValueText : LogValue → String
  | .null => "null"
  | .str value => renderTextString value
  | .int value => toString value
  | .nat value => toString value
  | .float value => toString value
  | .bool true => "true"
  | .bool false => "false"
  | .arr values =>
      "[" ++ String.intercalate "," (values.toList.map renderLogValueText) ++ "]"
  | .obj entries =>
      let renderField field := Internal.jsonString field.1 ++ ":" ++ renderLogValueText field.2
      "{" ++ String.intercalate "," (entries.toList.map renderField) ++ "}"

/-- Render ordered context or event fields as `key=value` pairs. -/
def renderBindings (bindings : List (String × LogValue)) : String :=
  String.intercalate " " <| bindings.map fun (key, value) =>
    key ++ "=" ++ renderLogValueText value

/-- Render a cause chain without discarding structured details. -/
partial def renderCauseText (cause : Cause) : String :=
  let detail := cause.detail.map (fun value => " " ++ renderLogValueText value) |>.getD ""
  let inner := cause.inner.map (fun value => " <- " ++ renderCauseText value) |>.getD ""
  cause.summary ++ detail ++ inner

/-- A stable compact layout suitable for console output and golden tests. -/
def compactText : Layout := fun event =>
  let base := timestampUtc event.timestamp ++ " " ++
    padRight event.level.toUpperString 5 ++ " " ++ event.logger ++ " [" ++
    renderBindings event.context ++ "] " ++ event.message
  let withFields :=
    if event.fields.isEmpty then base
    else base ++ " {" ++ renderBindings event.fields ++ "}"
  match event.cause with
  | none => withFields
  | some cause => withFields ++ " -- " ++ renderCauseText cause

/-- The compact layout terminated by exactly one line feed. -/
def compactTextLine : Layout :=
  compactText.withNewline

end Format
end Loggers
