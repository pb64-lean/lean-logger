import Std.Time
import CommonUtils.Codecs.Hex
import Loggers.Level
import Loggers.Value

namespace Loggers

/-- Structured failure information associated with an event. -/
structure Cause where
  summary : String
  detail : Option LogValue := none
  inner : Option Cause := none
deriving Repr, BEq, Inhabited

/-- Converts an error value into structured failure information. -/
class ToCause (ε : Type u) where
  toCause : ε → Cause

export ToCause (toCause)

instance : ToCause IO.Error where
  toCause error := { summary := toString error }

instance : ToCause String where
  toCause summary := { summary }

/-- Compile-time identity and source position of an event site. -/
structure Provenance where
  declaration : Lean.Name
  module : Lean.Name
  file? : Option String := none
  line? : Option Nat := none
  column? : Option Nat := none
deriving Repr, BEq, Inhabited

/-- A pair of nonzero, fixed-width identifiers and a byte of trace flags. -/
structure Correlation where
  private mk ::
  traceId : ByteArray
  spanId : ByteArray
  traceFlags : UInt8 := 1
deriving BEq

namespace Correlation

open CommonUtils.Codecs

/-- Accept a 16-byte trace ID and an 8-byte span ID. Each must have a nonzero byte. -/
def mk? (traceId spanId : ByteArray) (traceFlags : UInt8 := 1) : Option Correlation := do
  guard (traceId.size == 16 && spanId.size == 8)
  guard (traceId.data.any (· != 0) && spanId.data.any (· != 0))
  return ⟨traceId, spanId, traceFlags⟩

/-- Decode exactly 32, 16 and 2 hex digits respectively, in either case. -/
def fromHex? (traceId spanId : String) (traceFlags : String := "01") : Option Correlation := do
  let trace ← Hex.decodeFixed? 16 traceId
  let span ← Hex.decodeFixed? 8 spanId
  let flags ← Hex.decodeFixed? 1 traceFlags
  mk? trace span (← flags[0]?)

/-- The trace ID in lowercase hexadecimal, including leading zeros. -/
def traceIdHex (c : Correlation) : String := Hex.encodeLower c.traceId

/-- The span ID in lowercase hexadecimal, including leading zeros. -/
def spanIdHex (c : Correlation) : String := Hex.encodeLower c.spanId

/-- Both hexadecimal digits of the flags byte. -/
def traceFlagsHex (c : Correlation) : String := Hex.encodeLower ⟨#[c.traceFlags]⟩

instance : Repr Correlation where
  reprPrec c prec := reprPrec (c.traceIdHex, c.spanIdHex, c.traceFlagsHex) prec

end Correlation

/-- A fully strict event suitable for filters, queues, and appenders. -/
structure LogEvent where
  timestamp : Std.Time.Timestamp
  level : Level
  logger : String
  provenance : Provenance
  message : String
  cause : Option Cause := none
  context : List (String × LogValue) := []
  fields : List (String × LogValue) := []
  correlation? : Option Correlation := none
deriving Repr, BEq, Inhabited

end Loggers
