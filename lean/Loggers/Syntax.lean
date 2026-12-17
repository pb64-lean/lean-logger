import Lean.Elab.Term
import Loggers.Context

open Lean Elab Term

namespace Loggers

private def ensureFieldsLabel (label : TSyntax `ident) : MacroM Unit :=
  unless label.getId == `fields do
    Macro.throwErrorAt label "expected 'fields'"

private def validateFieldKeys (keys : Array (TSyntax `str)) : MacroM Unit := do
  let mut seen : List String := []
  for keySyntax in keys do
    let key := keySyntax.getString
    unless isValidStructuredKey key do
      Macro.throwErrorAt keySyntax s!"invalid event field name '{key}'"
    if seen.contains key then
      Macro.throwErrorAt keySyntax <|
        s!"duplicate event field '{key}'; each name may appear once in fields!"
    seen := key :: seen

syntax (name := provenanceStx) "provenance%" : term

/-- Elaborate the lexical declaration, module, file, and source position. -/
@[term_elab provenanceStx] def elabProvenance : TermElab := fun stx expectedType? => do
  let position ← getRefPosition
  let environment ← getEnv
  let declaration := (← getDeclName?).getD environment.mainModule
  let fileName ← getFileName
  let expanded ← `(Loggers.Provenance.mk
    $(quote declaration)
    $(quote environment.mainModule)
    (some $(quote fileName))
    (some $(quote position.line))
    (some $(quote position.column)))
  withMacroExpansion stx expanded <| elabTerm expanded expectedType?

syntax logField := str " := " term
syntax "fields!" "[" logField,* "]" : term

/-- Build heterogeneous event fields while retaining their inferred row. -/
macro_rules
  | `(fields! [$[$keys:str := $values:term],*]) => do
      validateFieldKeys keys
      let mut result ← `(Loggers.EventFields.empty)
      for key in keys, value in values do
        result ← `(Loggers.EventFields.insert $result $key $value)
      pure result

-- The enclosing `do` lifts nested actions *before* term macro expansion.
-- Parse each deferred argument as its own `do` block to delimit those lifts,
-- including when the entire logging form is nested inside another expression.
private def deferredArg (wrap : Syntax → Term) (p : Parser.Parser) : Parser.Parser :=
  Parser.withFn (fun parse => Parser.withResultOfFn parse fun arg => (wrap arg).raw) p

private def logMessage : Parser.Parser :=
  deferredArg (fun arg =>
    let message : TSyntax interpolatedStrKind := ⟨arg⟩
    Unhygienic.run `(do return s! $message)) (Parser.interpolatedStr Parser.termParser)

private def deferredTerm (p : Parser.Parser) : Parser.Parser :=
  deferredArg (fun arg =>
    let value : Term := ⟨arg⟩
    Unhygienic.run `(do return $value)) p

private def deferredAtom : Parser.Parser := deferredTerm (Parser.termParser Parser.maxPrec)
private def logFieldValues : Parser.Parser := deferredTerm Parser.termParser
syntax logFields := "(" ident ":=" logFieldValues ")"

private def fieldAction (arg : Option (TSyntax ``logFields)) : MacroM Term := do
  match arg with
  | none => `(pure Loggers.EventFields.empty)
  | some fields =>
      ensureFieldsLabel ⟨fields.raw[1]⟩
      pure ⟨fields.raw[3]⟩

/-- Emit an event with a deferred message and optional typed event fields. -/
macro "log!" level:term:max message:logMessage fields:(logFields)? : term => do
  let msg : Term := ⟨message.raw⟩
  let values ← fieldAction fields
  `(Loggers.logEventNamedM provenance% $level fun _ => do
      return (none, ← $values:term, ← $msg:term))

/-- Emit an event with a deferred cause, message, and optional typed event fields. -/
macro "logErr!" level:term:max error:deferredAtom message:logMessage fields:(logFields)? : term => do
  let cause : Term := ⟨error.raw⟩
  let msg : Term := ⟨message.raw⟩
  let values ← fieldAction fields
  `(Loggers.logEventNamedM provenance% $level fun _ => do
      return (some (Loggers.toCause (← $cause:term)), ← $values:term, ← $msg:term))

/-- Log only the error branch of an `Except` value and pass it through. -/
macro "logFailure!" level:deferredAtom result:term:max message:logMessage fields:(logFields)? : term => do
  let severity : Term := ⟨level.raw⟩
  let msg : Term := ⟨message.raw⟩
  let values ← fieldAction fields
  `(Loggers.logFailureWith $result fun error => do
      let lvl : Loggers.Level ← $severity:term
      Loggers.logEventNamedM provenance% lvl fun _ => do
        return (some (Loggers.toCause error), ← $values:term, ← $msg:term))

/-- Log and rethrow an `IO.Error` from an action. -/
macro "tapError!" level:deferredAtom action:term:max message:logMessage fields:(logFields)? : term => do
  let severity : Term := ⟨level.raw⟩
  let msg : Term := ⟨message.raw⟩
  let values ← fieldAction fields
  `(Loggers.Logger.tapErrorWith $action fun error => do
      let lvl : Loggers.Level ← $severity:term
      Loggers.logEventNamedM provenance% lvl fun _ => do
        return (some (Loggers.toCause error), ← $values:term, ← $msg:term))

end Loggers
