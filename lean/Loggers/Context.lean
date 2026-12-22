import Std.Data.HashMap.Basic
import Std.Data.HashSet
import Std.Sync.Mutex
import Loggers.Event

namespace Loggers

/-- A type-level association list used to index heterogeneous values. -/
abbrev Row := List (String × Type)

/-- The row carried by a logging computation. -/
abbrev ContextRow := Row

/-- The row carried by one event's structured fields. -/
abbrev FieldRow := Row

/-- Names present in a row, without inspecting its type components. -/
abbrev Row.keys (row : Row) : List String := row.map (·.1)

/-- Remove every binding with `key` from a row. -/
def Row.eraseKey (row : Row) (key : String) : Row :=
  match row with
  | [] => []
  | (current, valueType) :: rest =>
      if current = key then
        Row.eraseKey rest key
      else
        (current, valueType) :: Row.eraseKey rest key

/-- Runtime storage corresponding exactly to a row. -/
def Env : Row → Type
  | [] => PUnit
  | (_, valueType) :: rest => valueType × Env rest

/-- A lookup path and the decidable condition that every skipped key differs.
The condition is an output so instance search can collect the whole path before
Lean checks it against `true` at ordinary definitional equality transparency. -/
class KeyPath (row : Row) (key : String) (valueType : outParam Type)
    (visible : outParam Bool) where
  private mk ::
  private findImpl : visible = true → Env row → valueType

/-- Evidence that the first visible occurrence of `key` has type `valueType`. -/
abbrev HasKey (row : Row) (key : String) (valueType : Type) :=
  KeyPath row key valueType true

/-- Retrieve a typed value using canonical first-visible lookup evidence. -/
private def HasKey.find (key : String) [inst : HasKey row key valueType]
    (env : Env row) : valueType :=
  inst.findImpl rfl env

private instance headHasKey : HasKey ((key, valueType) :: rest) key valueType where
  findImpl _ env := env.1

private instance (priority := low) tailHasKey [inst : KeyPath rest key valueType visible] :
    KeyPath ((other, otherType) :: rest) key valueType (decide (other ≠ key) && visible) where
  findImpl proof env := inst.findImpl (Bool.and_eq_true_iff.mp proof).2 env.2

/-- Policy for a collision between two runtime-provided values. -/
inductive DynamicMergePolicy where
  | reject
  | preserve
  | overwrite
deriving Repr, BEq, DecidableEq, Inhabited

/-- A rejected runtime context or event-field boundary value. -/
inductive DynamicError where
  | invalidName (key : String)
  | duplicateInput (key : String)
  | typedCollision (key : String)
  | dynamicCollision (key : String)
deriving Repr, BEq, Inhabited

instance : ToString DynamicError where
  toString
    | .invalidName key => s!"invalid structured logging key: {key}"
    | .duplicateInput key => s!"duplicate incoming structured logging key: {key}"
    | .typedCollision key => s!"runtime key collides with typed key: {key}"
    | .dynamicCollision key => s!"runtime key collides with existing runtime key: {key}"

private abbrev PendingValue := String × Thunk LogValue

private def isValidKeyChar (char : Char) : Bool :=
  char.isAlphanum || char == '_' || char == '-' || char == '.' || char == ':'

/-- Structured context and event-field keys are deliberately conservative and bounded. -/
def isValidStructuredKey (key : String) : Bool :=
  !key.isEmpty && key.length ≤ 128 && key.toList.all isValidKeyChar

/-- Compatibility name for validation at runtime-computed boundaries. -/
def isValidDynamicKey (key : String) : Bool :=
  isValidStructuredKey key

private def keySetOfPending (pending : List PendingValue) : Std.HashSet String :=
  pending.foldl (fun keys item => keys.insert item.1) {}

private def selectVisiblePending (pending : List PendingValue) : List PendingValue :=
  let step (state : Std.HashSet String × List PendingValue) (item : PendingValue) :=
    if state.1.contains item.1 then
      state
    else
      (state.1.insert item.1, item :: state.2)
  (pending.foldl step ({}, [])).2

private def materializeCanonical
    (pending : List PendingValue)
    (dynamic : List (String × LogValue)) : List (String × LogValue) :=
  let visible := selectVisiblePending pending
  let typedKeys := visible.foldl (fun keys item => keys.insert item.1) ({} : Std.HashSet String)
  let typed := visible.map fun item => (item.1, item.2.get)
  let remaining := dynamic.filter fun item => !typedKeys.contains item.1
  typed ++ remaining

private def replaceDynamic
    (values : List (String × LogValue))
    (key : String)
    (value : LogValue) : List (String × LogValue) :=
  values.map fun item => if item.1 == key then (key, value) else item

private def validateIncoming
    (typedKeys : Std.HashSet String)
    (incoming : List (String × LogValue)) : Except DynamicError Unit := do
  let rec validateNames
      (remaining : List (String × LogValue))
      (seen : Std.HashSet String) : Except DynamicError Unit :=
    match remaining with
    | [] => .ok ()
    | (key, _) :: rest =>
        if !isValidStructuredKey key then
          .error (.invalidName key)
        else if seen.contains key then
          .error (.duplicateInput key)
        else
          validateNames rest (seen.insert key)
  let rec validateTypedCollisions
      (remaining : List (String × LogValue)) : Except DynamicError Unit :=
    match remaining with
    | [] => .ok ()
    | (key, _) :: rest =>
        if typedKeys.contains key then
          .error (.typedCollision key)
        else
          validateTypedCollisions rest
  validateNames incoming {}
  validateTypedCollisions incoming

private def mergeDynamicValues
    (typedKeys : Std.HashSet String)
    (policy : DynamicMergePolicy)
    (existing incoming : List (String × LogValue)) :
    Except DynamicError (List (String × LogValue)) := do
  validateIncoming typedKeys incoming
  let rec merge
      (current : List (String × LogValue))
      (remaining : List (String × LogValue)) :=
    match remaining with
    | [] => .ok current
    | (key, value) :: rest =>
        if current.any fun item => item.1 == key then
          match policy with
          | .reject => .error (.dynamicCollision key)
          | .preserve => merge current rest
          | .overwrite => merge (replaceDynamic current key value) rest
        else
          merge (current ++ [(key, value)]) rest
  merge existing incoming

/-- Typed, event-local structured fields. Construction is smart-constructor only. -/
structure EventFields (row : FieldRow) where
  private mk ::
  private env : Env row
  private pending : List PendingValue
  private dynamic : List (String × LogValue)

/-- An empty event-field set. -/
def EventFields.empty : EventFields [] :=
  { env := .unit, pending := [], dynamic := [] }

/-- Add a fresh typed event field. -/
def EventFields.insert
    (fields : EventFields row)
    (key : String)
    (value : valueType)
    [ToLogValue valueType]
    (_valid : isValidStructuredKey key := by decide)
    (_fresh : key ∉ Row.keys row := by decide) :
    EventFields ((key, valueType) :: row) :=
  { env := (value, fields.env)
    pending := (key, Thunk.mk fun _ => toLogValue value) :: fields.pending
    dynamic := fields.dynamic }

/-- Read a typed event field. -/
def EventFields.get
    (fields : EventFields row)
    (key : String)
    [HasKey row key valueType] : valueType :=
  HasKey.find key fields.env

/-- Validate and merge runtime-provided event fields. -/
def EventFields.mergeDynamic
    (fields : EventFields row)
    (policy : DynamicMergePolicy)
    (incoming : List (String × LogValue)) : Except DynamicError (EventFields row) := do
  let dynamic ← mergeDynamicValues (keySetOfPending fields.pending) policy fields.dynamic incoming
  pure { fields with dynamic }

private def EventFields.materialize (fields : EventFields row) : List (String × LogValue) :=
  materializeCanonical fields.pending fields.dynamic

/-- Effectful capabilities shared by every context in one logging run. -/
structure CoreCtx (m : Type → Type) where
  loggerOverride? : Option String := none
  enabled : String → Level → m Bool
  now : m Std.Time.Timestamp
  sink : LogEvent → m Unit
  close : m Unit

/-- Private context storage indexed by its exact typed row. -/
structure LogCtx (m : Type → Type) (row : ContextRow) where
  private mk ::
  private env : Env row
  private pending : List PendingValue
  private dynamic : List (String × LogValue)
  private core : CoreCtx m
  private correlation? : Option Correlation := none

private def LogCtx.root (core : CoreCtx m) : LogCtx m [] :=
  { env := .unit, pending := [], dynamic := [], core }

/-- A logging computation over a caller-selected carrier. -/
abbrev LoggerT (row : ContextRow) (m : Type → Type) (α : Type) :=
  ReaderT (LogCtx m row) m α

/-- The `IO` specialization used by application entry points. -/
abbrev Logger (row : ContextRow) := LoggerT row IO

/-- Run an empty-row computation with an already constructed core. -/
def runWith [Monad m] (core : CoreCtx m) (action : LoggerT [] m α) : m α :=
  action (LogCtx.root core)

private def extendCtx
    (key : String)
    (value : valueType)
    [ToLogValue valueType]
    (ctx : LogCtx m row) : LogCtx m ((key, valueType) :: row) :=
  { ctx with
    env := (value, ctx.env)
    pending := (key, Thunk.mk fun _ => toLogValue value) :: ctx.pending }

/-- Run an action under a fresh typed contextual binding. -/
def pushNew [Monad m]
    (key : String)
    (value : valueType)
    [ToLogValue valueType]
    (action : LoggerT ((key, valueType) :: row) m α)
    (_valid : isValidStructuredKey key := by decide)
    (_fresh : key ∉ Row.keys row := by decide) : LoggerT row m α :=
  ReaderT.adapt (extendCtx key value) action

/-- Deliberately shadow an existing typed contextual binding for one scope. -/
def rebindMDC [Monad m]
    (key : String)
    (value : valueType)
    [ToLogValue valueType]
    [HasKey row key oldType]
    (action : LoggerT ((key, valueType) :: row) m α) : LoggerT row m α :=
  ReaderT.adapt (extendCtx key value) action

/-- Read a statically known contextual binding. -/
def mdc [Monad m]
    (key : String)
    [HasKey row key valueType] : LoggerT row m valueType :=
  fun ctx => pure (HasKey.find key ctx.env)

/-- Read the newest typed binding or fall back to a dynamic value.
Only the selected binding is converted to a structured value. -/
def mdc? [Monad m] (key : String) : LoggerT row m (Option LogValue) :=
  fun ctx =>
    match ctx.pending.lookup key with
    | some value => pure (some value.get)
    | none => pure (ctx.dynamic.lookup key)

private def eraseEnv (key : String) : (row : Row) → Env row → Env (Row.eraseKey row key)
  | [], .unit => .unit
  | (current, _) :: rest, (value, env) => by
      simp only [Row.eraseKey]
      split
      · exact eraseEnv key rest env
      · exact (value, eraseEnv key rest env)

private def hideCtx (key : String) (ctx : LogCtx m row) : LogCtx m (Row.eraseKey row key) :=
  { ctx with
    env := eraseEnv key row ctx.env
    pending := ctx.pending.filter fun item => item.1 != key
    dynamic := ctx.dynamic.filter fun item => item.1 != key }

/-- Hide every typed and runtime binding with `key` for one scope. -/
def hideMDC [Monad m]
    (key : String)
    (action : LoggerT (Row.eraseKey row key) m α) : LoggerT row m α :=
  ReaderT.adapt (hideCtx key) action

private def clearCtx (ctx : LogCtx m row) : LogCtx m [] :=
  { ctx with env := .unit, pending := [], dynamic := [] }

/-- Run an action with no contextual bindings. -/
def clearMDC [Monad m] (action : LoggerT [] m α) : LoggerT row m α :=
  ReaderT.adapt clearCtx action

private def mergeDynamicCtx
    (ctx : LogCtx m row)
    (policy : DynamicMergePolicy)
    (incoming : List (String × LogValue)) : Except DynamicError (LogCtx m row) := do
  let dynamic ← mergeDynamicValues (keySetOfPending ctx.pending) policy ctx.dynamic incoming
  pure { ctx with dynamic }

/-- Add one runtime-computed contextual value, rejecting every collision. -/
def withDynMDC [Monad m]
    (key : String)
    (value : LogValue)
    (action : LoggerT row m α) : LoggerT row m (Except DynamicError α) :=
  fun ctx =>
    match mergeDynamicCtx ctx .reject [(key, value)] with
    | .error error => pure (.error error)
    | .ok extended => .ok <$> action extended

/-- Validate and merge runtime-computed contextual values. -/
def mergeDynMDC [Monad m]
    (policy : DynamicMergePolicy)
    (incoming : List (String × LogValue))
    (action : LoggerT row m α) : LoggerT row m (Except DynamicError α) :=
  fun ctx =>
    match mergeDynamicCtx ctx policy incoming with
    | .error error => pure (.error error)
    | .ok extended => .ok <$> action extended

private def withLoggerCtx (name : String) (ctx : LogCtx m row) : LogCtx m row :=
  { ctx with core := { ctx.core with loggerOverride? := some name } }

/-- Override the logger name for one dynamic scope. -/
def withLogger [Monad m]
    (name : String)
    (action : LoggerT row m α) : LoggerT row m α :=
  ReaderT.adapt (withLoggerCtx name) action

/-- Bind correlation for one scope, independently of logger and contextual bindings. -/
def withCorrelation [Monad m] (c : Correlation) (act : LoggerT row m α) : LoggerT row m α :=
  ReaderT.adapt (fun ctx => { ctx with correlation? := some c }) act

/-- Read the innermost correlation, if any. -/
def currentCorrelation? [Monad m] : LoggerT row m (Option Correlation) :=
  fun ctx => pure ctx.correlation?

/-- An immutable point-in-time context capture. -/
structure Snapshot (m : Type → Type) (row : ContextRow) where
  private mk ::
  private ctx : LogCtx m row

/-- Capture the current context for an explicitly owned callback or task. -/
def capture [Monad m] : LoggerT row m (Snapshot m row) :=
  fun ctx => pure ⟨ctx⟩

/-- Run an action using a captured context. -/
def Snapshot.run (snapshot : Snapshot m row) (action : LoggerT row m α) : m α :=
  action snapshot.ctx

/-- Spawn a task that captures exactly the current context value. -/
def Logger.concurrently
    (action : Logger row α)
    (priority := Task.Priority.default) : Logger row (Task (Except IO.Error α)) :=
  fun ctx => liftM (IO.asTask (action ctx) priority)

/-- Spawn a task from an explicit captured context. -/
def Snapshot.concurrently
    (snapshot : Snapshot IO row)
    (action : Logger row α)
    (priority := Task.Priority.default) : BaseIO (Task (Except IO.Error α)) :=
  IO.asTask (snapshot.run action) priority

/-- Run the payload action in the caller's context only after the level gate passes. -/
def logEventNamedM [Monad m]
    (site : Provenance)
    (level : Level)
    (build : Unit → LoggerT row m (Option Cause × EventFields fieldRow × String)) :
    LoggerT row m Unit :=
  fun ctx => do
    let name := ctx.core.loggerOverride?.getD site.declaration.toString
    if ← ctx.core.enabled name level then
      let (cause, eventFields, message) ← build () ctx
      ctx.core.sink {
        timestamp := (← ctx.core.now)
        level
        logger := name
        provenance := site
        message
        cause
        context := materializeCanonical ctx.pending ctx.dynamic
        fields := eventFields.materialize
        correlation? := ctx.correlation?
      }

/-- Build and emit one event after its level gate accepts it. -/
def logEventNamed [Monad m]
    (site : Provenance)
    (level : Level)
    (cause : Thunk (Option Cause))
    (fields : Thunk (EventFields fieldRow))
    (message : Thunk String) : LoggerT row m Unit :=
  logEventNamedM site level fun _ => pure (cause.get, fields.get, message.get)

-- Runtime observers and core logging callbacks share this thread-local depth.
-- A discarded operation can have observers of its own, but cannot forward a
-- cached error to any observer outside it, even one from another runtime.
private initialize replayDepths : Std.Mutex (Std.HashMap UInt64 Nat) ← Std.Mutex.new {}

structure Internal.ReplayScope where
  tid : UInt64
  depth : Nat
deriving BEq

def Internal.replayScope : BaseIO Internal.ReplayScope := do
  let tid ← IO.getTID
  let depth ← replayDepths.atomically do return (← get).getD tid 0
  return { tid, depth }

/-- Isolate errors consumed by a logging callback from enclosing failure observers.
Pure carriers have no runtime observers. IO carriers restore the scope on every exit. -/
class MonadReplayScope (m : Type → Type) where
  withIsolatedReplays : {α : Type} → m α → m α

export MonadReplayScope (withIsolatedReplays)

instance [Monad m] [MonadLiftT BaseIO m] [MonadFinally m] : MonadReplayScope m where
  withIsolatedReplays action := do
    let tid ← IO.getTID
    replayDepths.atomically (m := BaseIO) do
      modify fun depths => depths.alter tid fun depth => some (depth.getD 0 + 1)
    try
      action
    finally
      replayDepths.atomically (m := BaseIO) do
        modify fun depths => depths.alter tid fun
          | some (n + 2) => some (n + 1)
          | _ => none

instance : MonadReplayScope Id := ⟨id⟩
instance : MonadReplayScope (Except ε) := ⟨id⟩
instance : MonadReplayScope (EStateM ε σ) := ⟨id⟩

instance (priority := low) [Monad n] [MonadControl m n] [Monad m] [MonadReplayScope m] :
    MonadReplayScope n where
  withIsolatedReplays action := controlAt m fun run => withIsolatedReplays (run action)

def Internal.discardLoggingError [Monad m] [MonadExceptOf IO.Error m] [MonadReplayScope m]
    (action : m Unit) : m Unit :=
  withIsolatedReplays (tryCatchThe IO.Error action fun _ => pure ())

/-- Observe only a failed result, preserving it even if logging fails. -/
def logFailureWith [Monad m] [MonadExceptOf IO.Error m] [MonadReplayScope m]
    (result : Except errorType α)
    (onError : errorType → LoggerT row m Unit) : LoggerT row m (Except errorType α) :=
  fun ctx => do
    if let .error error := result then
      Internal.discardLoggingError (onError error ctx)
    pure result

/-- Log the error branch of a result and pass the result through unchanged. -/
def logFailureNamed [Monad m] [MonadExceptOf IO.Error m] [MonadReplayScope m] [ToCause errorType]
    (site : Provenance)
    (level : Level)
    (result : Except errorType α)
    (fields : Thunk (EventFields fieldRow))
    (message : Thunk String) : LoggerT row m (Except errorType α) :=
  logFailureWith result fun error =>
    logEventNamed site level (Thunk.mk fun _ => some (toCause error)) fields message

/-- Observe a thrown error without letting logging replace it. -/
def Logger.tapErrorWith
    (action : Logger row α)
    (onError : IO.Error → Logger row Unit) : Logger row α := do
  try
    action
  catch error =>
    Internal.discardLoggingError (onError error)
    throw error

/-- Log an `IO.Error` from an action and rethrow the original error. Logging
failure during this path is observational and cannot replace the primary error. -/
def Logger.tapError
    (site : Provenance)
    (level : Level)
    (fields : Thunk (EventFields fieldRow))
    (message : Thunk String)
    (action : Logger row α) : Logger row α :=
  Logger.tapErrorWith action fun error =>
    logEventNamed site level (Thunk.mk fun _ => some (toCause error)) fields message

end Loggers
