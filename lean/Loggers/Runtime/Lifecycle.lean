import Loggers.Runtime.Config
import Loggers.Runtime.Appender
import Init.System.Promise

namespace Loggers
namespace Runtime

private abbrev RuntimeCloseResult := Except Internal.LifecycleFailure Unit

private inductive RuntimePhase where
  | open
  | closing
      (drained : IO.Promise Unit)
      (done : IO.Promise RuntimeCloseResult)
  | closed (result : RuntimeCloseResult)

private structure RuntimeState where
  phase : RuntimePhase := .open
  inFlight : Nat := 0

/-- A started logging runtime and its empty-row core context. -/
structure StartedRuntime where
  private mk ::
  core : CoreCtx IO
  private appenders : Array StartedAppender
  private services : RuntimeServices
  private state : Std.Mutex RuntimeState

-- Report each failure in its own appender's scope and still visit every appender.
private def runLifecycle
    (services : RuntimeServices)
    (appenders : Array StartedAppender)
    (operation : DiagnosticOperation)
    (action : StartedAppender → IO Unit) : IO (Option Internal.LifecycleFailure) := do
  let mut failure? := none
  for appender in appenders do
    let next? ← Internal.attemptLifecycle services appender operation (action appender)
    failure? := Option.merge Internal.LifecycleFailure.combine failure? next?
  pure failure?

private def closeAppenders
    (services : RuntimeServices)
    (appenders : Array StartedAppender) : IO (Option Internal.LifecycleFailure) :=
  runLifecycle services appenders.reverse .close StartedAppender.close

private def startAppenders
    (services : RuntimeServices)
    (specs : List AppenderSpec)
    (started : Array StartedAppender := #[]) : IO (Array StartedAppender) := do
  match specs with
  | [] => pure started
  | spec :: rest =>
      let start := spec.startWithFailureReporting services started
      match ← start.toBaseIO with
      | .ok appender => startAppenders services rest (started.push appender)
      | .error error =>
        discard <| closeAppenders services started
        throw error

private def admitEvent (state : Std.Mutex RuntimeState) : IO Bool :=
  state.atomically do
    let current ← get
    match current.phase with
    | .open =>
        set { current with inFlight := current.inFlight + 1 }
        pure true
    | .closing .. | .closed .. =>
        pure false

private def releaseEvent (state : Std.Mutex RuntimeState) : IO Unit :=
  state.atomically do
    let current ← get
    let remaining := current.inFlight - 1
    set { current with inFlight := remaining }
    match current.phase with
    | .closing drained _ =>
        if remaining == 0 then
          liftM (drained.resolve ())
    | .open | .closed .. =>
        pure ()

private def emitRuntime
    (state : Std.Mutex RuntimeState)
    (services : RuntimeServices)
    (appenders : Array StartedAppender)
    (event : LogEvent) : IO Unit := do
  if !(← admitEvent state) then
    services.reportFor appenders {
      component := "runtime"
      operation := .append
      message := "event rejected after logging runtime began closing"
    }
  else
    try
      routeEvent services appenders event
    catch error =>
      releaseEvent state
      throw error
    releaseEvent state

private def awaitUnitPromise (label : String) (promise : IO.Promise Unit) : IO Unit := do
  match ← IO.wait promise.result? with
  | some () => pure ()
  | none => throw <| IO.userError s!"{label} promise was dropped"

private def awaitClosePromise
    (promise : IO.Promise RuntimeCloseResult) : IO RuntimeCloseResult := do
  match ← IO.wait promise.result? with
  | some result => pure result
  | none => throw <| IO.userError "runtime close promise was dropped"

private def replayResult (services : RuntimeServices) : RuntimeCloseResult → IO Unit
  | .ok () => pure ()
  | .error failure => failure.rethrow services

private inductive RuntimeSnapshot where
  | open
  | closing (done : IO.Promise RuntimeCloseResult)
  | closed (result : RuntimeCloseResult)

private def snapshotRuntime (state : Std.Mutex RuntimeState) : IO RuntimeSnapshot :=
  state.atomically do
    match (← get).phase with
    | .open => pure .open
    | .closing _ done => pure (.closing done)
    | .closed result => pure (.closed result)

private def flushRuntime
    (state : Std.Mutex RuntimeState)
    (services : RuntimeServices)
    (appenders : Array StartedAppender) : IO Unit := do
  match ← snapshotRuntime state with
  | .open =>
      match ← runLifecycle services appenders .flush StartedAppender.flush with
      | some failure => failure.rethrow services
      | none => pure ()
  | .closing done =>
      replayResult services (← awaitClosePromise done)
  | .closed result =>
      replayResult services result

private inductive CloseDecision where
  | owner
      (drained : IO.Promise Unit)
      (done : IO.Promise RuntimeCloseResult)
      (alreadyDrained : Bool)
  | wait (done : IO.Promise RuntimeCloseResult)
  | finished (result : RuntimeCloseResult)

private def closeRuntime
    (state : Std.Mutex RuntimeState)
    (services : RuntimeServices)
    (appenders : Array StartedAppender) : IO Unit := do
  let candidateDrained ← IO.Promise.new
  let candidateDone ← IO.Promise.new
  let decision : CloseDecision ← state.atomically do
    let current ← get
    match current.phase with
    | .open =>
        set { current with phase := .closing candidateDrained candidateDone }
        pure <| CloseDecision.owner candidateDrained candidateDone (current.inFlight == 0)
    | .closing _ done =>
        pure (CloseDecision.wait done)
    | .closed result =>
        pure (CloseDecision.finished result)
  match decision with
  | .wait done =>
      replayResult services (← awaitClosePromise done)
  | .finished result =>
      replayResult services result
  | .owner drained done alreadyDrained =>
      if alreadyDrained then
        drained.resolve ()
      -- Wake blocking admission while keeping every destination alive for routes
      -- that crossed the runtime fence before shutdown began.
      let quiesceFailure? ← runLifecycle services appenders .close StartedAppender.quiesce
      awaitUnitPromise "runtime drain" drained
      let closeFailure? ← closeAppenders services appenders
      let failure? := Option.merge Internal.LifecycleFailure.combine quiesceFailure? closeFailure?
      let result : RuntimeCloseResult := match failure? with
        | some failure => .error failure
        | none => .ok ()
      state.atomically do
        modify fun current => { current with phase := .closed result }
      done.resolve result
      replayResult services result

-- Link the runtime and retain explicit claims once at entry, across every
-- appender, any drain or join, and the final replay. Hooks remain unpinned.
private def withExplicitSuppression
    (operation : Std.Mutex RuntimeState → RuntimeServices → Array StartedAppender → IO Unit)
    (state : Std.Mutex RuntimeState) (services : RuntimeServices)
    (appenders : Array StartedAppender) : IO Unit :=
  services.withOperationGuards (operation state services appenders) appenders

/-- Check all decorator options before acquiring any appenders in declaration order. -/
def CompiledConfig.start (config : CompiledConfig) : IO StartedRuntime := do
  let services ← config.runtimeServices.activate
  for spec in config.appenderSpecs do
    if let some message := spec.validationError? then
      let error := IO.userError message
      services.reportFor #[] { component := spec.name, operation := .startup, message }
      throw error
  let appenders ← startAppenders services config.appenderSpecs.toList
  let state ← Std.Mutex.new ({} : RuntimeState)
  let close := withExplicitSuppression closeRuntime state services appenders
  let core : CoreCtx IO := {
    enabled := fun logger level => pure (config.enabled logger level)
    now := config.timestampNow
    sink := emitRuntime state services appenders
    close
  }
  pure ⟨core, appenders, services, state⟩

/-- Validate and start a logging configuration. -/
def LogConfig.start (config : LogConfig) : IO StartedRuntime :=
  match config.compile with
  | .error error => throw <| IO.userError (toString error)
  | .ok compiled => compiled.start

/-- Flush every appender while keeping the runtime open.

This is not a global producer barrier. Callers that need every previously
started emission included must synchronize those producers before flushing. -/
def StartedRuntime.flush (runtime : StartedRuntime) : IO Unit :=
  withExplicitSuppression flushRuntime runtime.state runtime.services runtime.appenders

/-- Close every appender in reverse acquisition order exactly once.

The runtime first fences new sink calls, quiesces blocking decorators without
releasing their children, waits for every already-admitted route, then closes
appenders in reverse acquisition order. Application-owned producer tasks should
still be stopped before close when the application needs to know that they
submitted all intended events.

Each appender reports failures in its own scope. Close and subsequent flushes
replay the first error. An observer inherits suppression only if its guard
participated in every failure and all failures were suppressed. -/
def StartedRuntime.close (runtime : StartedRuntime) : IO Unit :=
  runtime.core.close

/-- Run one empty-row logging computation under a bracketed runtime.

An application failure remains primary if shutdown also fails. The bracket
assumes the action has quiesced any logging producers it started before it
returns. -/
def run (config : LogConfig) (action : Logger [] α) : IO α := do
  let runtime ← config.start
  match ← (runWith runtime.core action).toBaseIO with
  | .ok value =>
      runtime.close
      pure value
  | .error applicationError =>
      -- Isolate the shutdown replay without linking sibling appenders through the fallback.
      discard <| runtime.services.attemptObserved #[] runtime.close
        (some ("runtime", .close)) fun error =>
          s!"shutdown also failed while preserving the application error: {error}"
      throw applicationError

end Runtime

/-- Public code-based runtime configuration. -/
abbrev LogConfig := Runtime.LogConfig

/-- Run an action with a code-based configuration and bracketed logging resources. -/
def run (config : LogConfig := {}) (action : Logger [] α) : IO α :=
  Runtime.run config action

end Loggers
