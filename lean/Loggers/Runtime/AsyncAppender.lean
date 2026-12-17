import Loggers.Runtime.Appender

namespace Loggers
namespace Runtime

/-- Behavior when an asynchronous appender's event capacity is exhausted.

`dropOldest` may evict an event whose earlier offer returned an admitted result
if that event has not yet been removed from the bounded queue. Pending flush
barriers fence eviction: only events after the latest barrier are candidates,
and an incoming event is dropped as `droppedNewest` when none is available. -/
inductive OverflowPolicy where
  | block
  | dropNewest
  | dropOldest
deriving Repr, BEq, DecidableEq, Inhabited

/-- Configuration rejected before an asynchronous worker is started. -/
inductive AsyncConfigError where
  | zeroCapacity
deriving Repr, BEq, DecidableEq, Inhabited

instance : ToString AsyncConfigError where
  toString
    | .zeroCapacity => "asynchronous appender capacity must be positive"

/-- Bounded asynchronous delivery configuration. -/
structure AsyncOptions where
  capacity : Nat := 1024
  overflowPolicy : OverflowPolicy := .block
deriving Repr, BEq, Inhabited

/-- Validate asynchronous delivery configuration without acquiring resources. -/
def AsyncOptions.validate (options : AsyncOptions) : Except AsyncConfigError Unit :=
  if options.capacity = 0 then .error .zeroCapacity else .ok ()

/-- Lifecycle state observed by admission and statistics snapshots. -/
inductive AsyncPhase where
  | open
  | closing
  | closed
  | failed
deriving Repr, BEq, DecidableEq, Inhabited

/-- The exact outcome of one event admission attempt.

`droppedNewest` describes which event was lost, so it can also be returned by
`dropOldest` when a pending flush barrier protects every queued event. -/
inductive Admission where
  | admitted
  | droppedNewest
  | admittedAfterDropOldest
  | quiesced
  | rejected (phase : AsyncPhase)
deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether the supplied event entered the queue at the end of its offer.

With `dropOldest`, a later offer may still evict an admitted queued event. -/
def Admission.isAdmitted : Admission → Bool
  | .admitted | .admittedAfterDropOldest => true
  | .droppedNewest | .quiesced | .rejected _ => false

/-- A coherent snapshot of asynchronous delivery counters and queue state. -/
structure AsyncStats where
  phase : AsyncPhase
  /-- Whether blocking admission has been made prompt for owner shutdown. -/
  quiescing : Bool
  /-- Normal admitted events still retained in the bounded queue. -/
  queued : Nat
  /-- Owner-only terminal events retained outside the normal capacity budget. -/
  queuedTerminal : Nat
  pendingFlushes : Nat
  /-- Calls made through `offer`. -/
  offered : Nat
  /-- Normal offers that entered the queue, including ones later evicted. -/
  admitted : Nat
  /-- Owner-only events accepted atomically with the close fence. -/
  terminalAdmitted : Nat
  /-- Normal events whose immediate child append completed successfully. -/
  delivered : Nat
  /-- Terminal batch entries whose child close operation completed successfully. -/
  terminalDelivered : Nat
  droppedNewest : Nat
  droppedOldest : Nat
  /-- Admitted queued events cleared by supervised worker failure. -/
  discardedOnFailure : Nat
  rejected : Nat
  appendFailures : Nat
  flushFailures : Nat
  closeFailures : Nat
deriving Repr, BEq, Inhabited

private structure Counters where
  offered : Nat := 0
  admitted : Nat := 0
  terminalAdmitted : Nat := 0
  delivered : Nat := 0
  terminalDelivered : Nat := 0
  droppedNewest : Nat := 0
  droppedOldest : Nat := 0
  discardedOnFailure : Nat := 0
  rejected : Nat := 0
  appendFailures : Nat := 0
  flushFailures : Nat := 0
  closeFailures : Nat := 0

-- Close and late flush callers can receive a failure from an earlier quiescence.
private abbrev BarrierResult := Except Internal.LifecycleFailure Unit

private inductive WorkItem where
  | event (event : LogEvent) (suppression : SuppressionSnapshot)
  | flush (result : IO.Promise BarrierResult) (suppression : SuppressionSnapshot)
  | failure (error : IO.Error)

private structure TerminalBatch where
  events : Array LogEvent := #[]
  suppression : SuppressionSnapshot := .empty

private structure AsyncState where
  phase : AsyncPhase := .open
  quiescing : Bool := false
  quiesceStarted : Bool := false
  quiesceComplete : Bool := false
  quiesceFailure? : Option Internal.LifecycleFailure := none
  queue : Std.Queue WorkItem := Std.Queue.empty
  queuedEvents : Nat := 0
  terminalBatch : TerminalBatch := {}
  counters : Counters := {}

private structure AsyncShared where
  options : AsyncOptions
  child : StartedAppender
  services : RuntimeServices
  releaseLinks : BaseIO Unit
  state : Std.Mutex AsyncState
  workAvailable : Std.Condvar
  spaceAvailable : Std.Condvar
  closeResult : IO.Promise BarrierResult

/-- A bounded asynchronous appender and the exact worker that owns its child. -/
structure AsyncAppender where
  name : String
  private shared : AsyncShared
  private worker : Task (Except IO.Error Unit)
  private flushLock : Std.Mutex Unit

private def reportAppendFailure (shared : AsyncShared) (message : String) : IO Unit :=
  shared.services.reportFor #[shared.child] {
    component := shared.child.name
    operation := .append
    message
  }

private def awaitBarrier (promise : IO.Promise BarrierResult) : IO BarrierResult := do
  match ← IO.wait promise.result? with
  | some result => pure result
  | none => pure (.error (.ofError (IO.userError "asynchronous appender barrier was dropped")))

private def awaitQuiescenceFailure (shared : AsyncShared) : IO (Option Internal.LifecycleFailure) :=
  shared.state.atomically do
    shared.workAvailable.waitUntil shared.state do
      pure (← get).quiesceComplete
    pure (← get).quiesceFailure?

private def startQuiescence (shared : AsyncShared) : IO Unit := do
  let ownsQuiescence ← shared.state.atomically do
    let state ← get
    if state.quiesceComplete || state.quiesceStarted then
      pure false
    else
      set {
        state with
        quiescing := true
        quiesceStarted := true
        quiesceFailure? := none
      }
      liftM shared.spaceAvailable.notifyAll
      pure true
  if ownsQuiescence then
    let failure? ← Internal.attemptWithDisposition shared.services #[shared.child] shared.child.quiesce
    shared.state.atomically do
      modify fun state => {
        state with quiesceComplete := true, quiesceFailure? := failure?
      }
      liftM shared.workAvailable.notifyAll

private def quiesceShared (shared : AsyncShared) : IO Unit := do
  startQuiescence shared
  if let some failure ← awaitQuiescenceFailure shared then
    failure.rethrow shared.services

private def queueFromList (items : List WorkItem) : Std.Queue WorkItem :=
  items.foldl (fun queue item => queue.enqueue item) Std.Queue.empty

private def dropOldestUnfencedEvent
    (queue : Std.Queue WorkItem) : Option (Std.Queue WorkItem) := Id.run do
  let items := queue.toArray
  -- Only the suffix after the last barrier is eligible. Its first item,
  -- if present, is the oldest evictable event.
  let mut first := 0
  for h : i in [:items.size] do
    match items[i] with
    | .event .. => pure ()
    | .flush .. | .failure _ => first := i + 1
  if h : first < items.size then
    return some { dList := (items.eraseIdx first h).toList }
  return none

private def rejectAdmission (phase : AsyncPhase) : Std.AtomicT AsyncState IO Admission := do
  modify fun state => {
    state with counters := { state.counters with rejected := state.counters.rejected + 1 }
  }
  pure (.rejected phase)

private def rejectQuiesced : Std.AtomicT AsyncState IO Admission := do
  modify fun state => {
    state with counters := { state.counters with rejected := state.counters.rejected + 1 }
  }
  pure .quiesced

private def AsyncShared.suppressionSnapshot (shared : AsyncShared)
    (initial : SuppressionSnapshot := .empty) : IO SuppressionSnapshot :=
  shared.services.captureSuppression shared.child initial

private def enqueueEvent
    (shared : AsyncShared)
    (event : LogEvent)
    (suppression : SuppressionSnapshot)
    (admission : Admission := .admitted) : Std.AtomicT AsyncState IO Admission := do
  -- A hook can start or finish while the offer waits for space.
  let suppression ← shared.suppressionSnapshot suppression
  modify fun state => {
    state with
    queue := state.queue.enqueue (.event event suppression)
    queuedEvents := state.queuedEvents + 1
    counters := { state.counters with admitted := state.counters.admitted + 1 }
  }
  liftM shared.workAvailable.notifyOne
  pure admission

private def offerWithOwnership
    (appender : AsyncAppender)
    (event : LogEvent)
    (alreadyOwned : Bool) : IO Admission := do
  let suppression ← appender.shared.suppressionSnapshot
  appender.shared.state.atomically do
    modify fun state => {
      state with counters := { state.counters with offered := state.counters.offered + 1 }
    }
    let initial ← get
    if initial.phase != .open then
      rejectAdmission initial.phase
    else if initial.quiescing && !alreadyOwned then
      rejectQuiesced
    else
      match appender.shared.options.overflowPolicy with
      | .block =>
          appender.shared.spaceAvailable.waitUntil appender.shared.state do
            let state ← get
            pure (
              state.phase != .open || (state.quiescing && !alreadyOwned) ||
              state.queuedEvents < appender.shared.options.capacity)
          let state ← get
          if state.phase != .open then
            rejectAdmission state.phase
          else if state.quiescing && !alreadyOwned then
            rejectQuiesced
          else
            enqueueEvent appender.shared event suppression
      | .dropNewest =>
          if initial.queuedEvents < appender.shared.options.capacity then
            enqueueEvent appender.shared event suppression
          else
            modify fun state => {
              state with counters := {
                state.counters with droppedNewest := state.counters.droppedNewest + 1
              }
            }
            pure .droppedNewest
      | .dropOldest =>
          if initial.queuedEvents < appender.shared.options.capacity then
            enqueueEvent appender.shared event suppression
          else
            match dropOldestUnfencedEvent initial.queue with
            | none =>
                modify fun state => {
                  state with counters := {
                    state.counters with droppedNewest := state.counters.droppedNewest + 1
                  }
                }
                pure .droppedNewest
            | some remaining =>
                set {
                  initial with
                  queue := remaining
                  queuedEvents := initial.queuedEvents - 1
                  counters := {
                    initial.counters with
                    droppedOldest := initial.counters.droppedOldest + 1
                  }
                }
                enqueueEvent appender.shared event suppression .admittedAfterDropOldest

/-- Offer one event and report whether ownership transferred to the worker.

Owner quiescence rejects ordinary offers, including ones blocked for capacity.
Appender decorators use a separate retained path for events whose ownership was
already transferred before the enclosing lifecycle fence. -/
def AsyncAppender.offer (appender : AsyncAppender) (event : LogEvent) : IO Admission :=
  appender.shared.services.withOperationGuards (offerWithOwnership appender event false)

private def takeWork (shared : AsyncShared) : IO (Option WorkItem) :=
  shared.state.atomically do
    shared.workAvailable.waitUntil shared.state do
      let state ← get
      pure <| match state.queue.dequeue? with
        | some (.failure _, _) => state.quiesceComplete
        | some _ => true
        | none => state.phase != .open && state.quiesceComplete
    let state ← get
    match state.queue.dequeue? with
    | some (item, remaining) =>
        let removesEvent := item matches .event ..
        set {
          state with
          queue := remaining
          queuedEvents := if removesEvent then state.queuedEvents - 1 else state.queuedEvents
        }
        if removesEvent then
          liftM shared.spaceAvailable.notifyAll
        pure (some item)
    | none => pure none

private def recordDelivery (shared : AsyncShared) : IO Unit :=
  shared.state.atomically do
    modify fun state => {
      state with counters := { state.counters with delivered := state.counters.delivered + 1 }
    }

private def recordTerminalDelivery (shared : AsyncShared) (count : Nat) : IO Unit :=
  shared.state.atomically do
    modify fun state => {
      state with counters := {
        state.counters with terminalDelivered := state.counters.terminalDelivered + count
      }
    }

private def recordAppendFailure (shared : AsyncShared) : IO Unit :=
  shared.state.atomically do
    modify fun state => {
      state with counters := {
        state.counters with appendFailures := state.counters.appendFailures + 1
      }
    }

private def recordFlushFailure (shared : AsyncShared) : IO Unit :=
  shared.state.atomically do
    modify fun state => {
      state with counters := {
        state.counters with flushFailures := state.counters.flushFailures + 1
      }
    }

private def recordCloseFailure (shared : AsyncShared) : IO Unit :=
  shared.state.atomically do
    modify fun state => {
      state with counters := {
        state.counters with closeFailures := state.counters.closeFailures + 1
      }
    }

private def processEvent
    (shared : AsyncShared)
    (event : LogEvent) : IO Unit := do
  let child := shared.child
  let failure? ← Internal.attemptLifecycle shared.services child .append (child.append event)
  if failure?.isSome then recordAppendFailure shared else recordDelivery shared

private def processWork (shared : AsyncShared) : WorkItem → IO Unit
  | .event event suppression =>
      -- Forward claims that began after admission as well as the event's own.
      suppression.withGuards <|
        shared.services.withForwardedSuppression shared.child (processEvent shared event)
  | .flush result suppression => do
      -- A child flush can join a failing worker. The observer links the
      -- child without keeping that worker's diagnostic hook alive.
      let suppression ← Internal.captureLifecycleSuppression shared.services shared.child suppression
      let failure? ← suppression.withExplicitSuppression <|
        Internal.attemptWithDisposition shared.services #[shared.child] shared.child.flush
      match failure? with
      | none => result.resolve (.ok ())
      | some failure =>
          recordFlushFailure shared
          result.resolve (.error failure)
  | .failure error => throw error

private def finish
    (shared : AsyncShared)
    (result : BarrierResult) : IO Unit := do
  shared.state.atomically do
    modify fun state => match result with
      | .ok () => { state with phase := .closed }
      | .error _ => { state with phase := .failed }
    liftM shared.spaceAvailable.notifyAll
    liftM shared.workAvailable.notifyAll

private def AsyncShared.retireChild (shared : AsyncShared) (batch : TerminalBatch) : IO Unit :=
  shared.services.closeAfterFor shared.child batch.events batch.suppression

private def closeChild (shared : AsyncShared) (batch : TerminalBatch) :
    IO (Option Internal.LifecycleFailure) :=
  batch.suppression.withExplicitSuppression <|
    Internal.attemptWithDisposition shared.services #[shared.child] (shared.retireChild batch)

private def shutdownChild (shared : AsyncShared) : IO BarrierResult := do
  let quiesceFailure? ← awaitQuiescenceFailure shared
  let batch ← shared.state.atomically do
    let state ← get
    set { state with terminalBatch := {} }
    pure state.terminalBatch
  let closeFailure? ← closeChild shared batch
  if quiesceFailure?.isSome || closeFailure?.isSome then
    recordCloseFailure shared
  if closeFailure?.isNone then
    recordTerminalDelivery shared batch.events.size
  let result := Internal.combineShutdownFailures "asynchronous" quiesceFailure? closeFailure?
  finish shared result
  return result

private def workerLoop (shared : AsyncShared) : IO BarrierResult := do
  let mut running := true
  while running do
    match ← takeWork shared with
    | some work => processWork shared work
    | none =>
        running := false
  shutdownChild shared

private def queuedBarriers (queue : Std.Queue WorkItem) : List (IO.Promise BarrierResult) :=
  queue.toArray.toList.filterMap fun
    | .event .. => none
    | .flush result _ => some result
    | .failure _ => none

private def failWorker (shared : AsyncShared) (error : IO.Error) : IO BarrierResult := do
  let (barriers, batch) ← shared.state.atomically do
    let state ← get
    let barriers := queuedBarriers state.queue
    set {
      state with
      phase := .failed
      queue := Std.Queue.empty
      queuedEvents := 0
      terminalBatch := {}
      counters := {
        state.counters with
        discardedOnFailure :=
          state.counters.discardedOnFailure + state.queuedEvents
      }
    }
    liftM shared.spaceAvailable.notifyAll
    liftM shared.workAvailable.notifyAll
    pure (barriers, state.terminalBatch)
  -- Suppression can begin while the failure request waits behind in-flight work.
  let suppression ← Internal.captureLifecycleSuppression shared.services shared.child
    batch.suppression (terminal := true)
  let failure := Internal.workerFailure shared.services shared.child error suppression
  let result : BarrierResult := .error failure
  for barrier in barriers do
    barrier.resolve result
  suppression.withExplicitSuppression do
    if suppression.isEmpty then
      reportAppendFailure shared s!"asynchronous worker failed: {error}"
    let retire (action : IO Unit) :=
      Internal.attemptLifecycle shared.services shared.child .close action
    let quiesceFailure? ← retire (quiesceShared shared)
    let closeFailure? ← retire (shared.retireChild batch)
    if quiesceFailure?.isSome || closeFailure?.isSome then
      recordCloseFailure shared
    if closeFailure?.isNone then
      recordTerminalDelivery shared batch.events.size
  return result

private def supervisedWorker (shared : AsyncShared) : IO Unit := do
  -- The worker owns retirement even on a supervised failure with no close caller.
  let result ← try
      workerLoop shared
    catch error =>
      failWorker shared error
    finally
      shared.releaseLinks
  shared.closeResult.resolve result

/-- Start a bounded worker that takes exclusive lifecycle ownership of `child`
after options validate. Acquisition failure retires the child before returning. -/
def AsyncAppender.start
    (child : StartedAppender)
    (services : RuntimeServices := {})
    (options : AsyncOptions := {}) : IO AsyncAppender := do
  match options.validate with
  | .error error => throw <| IO.userError (toString error)
  | .ok () => pure ()
  Internal.startDecorator services child fun services releaseLinks => do
    let shared : AsyncShared := {
      options
      child
      services
      releaseLinks
      state := ← Std.Mutex.new ({} : AsyncState)
      workAvailable := ← Std.Condvar.new
      spaceAvailable := ← Std.Condvar.new
      closeResult := ← IO.Promise.new
    }
    let flushLock ← Std.Mutex.new ()
    let worker ← IO.asTask (supervisedWorker shared) .dedicated
    pure {
      name := child.name
      shared
      worker
      flushLock
    }

private def enqueueFlushBarrier (shared : AsyncShared)
    (suppression : SuppressionSnapshot) : IO (IO.Promise BarrierResult) :=
  shared.state.atomically do
    let state ← get
    if state.phase == .open then
      let result ← IO.Promise.new
      let suppression ← Internal.captureLifecycleSuppression shared.services shared.child suppression
      set { state with queue := state.queue.enqueue (.flush result suppression) }
      liftM shared.workAvailable.notifyOne
      pure result
    else
      pure shared.closeResult

/-- Process retained queue entries ordered before this barrier, then flush the child.

Under `dropOldest`, an event admitted earlier but evicted before processing is
not covered by this guarantee. Concurrent producers require external
synchronization when a global admission barrier is needed. -/
def AsyncAppender.flush (appender : AsyncAppender) : IO Unit :=
  Internal.withLifecycleSuppression appender.shared.services appender.shared.child fun suppression => do
    let result ← appender.flushLock.atomically do
      let barrier ← enqueueFlushBarrier appender.shared suppression
      liftM (awaitBarrier barrier)
    if let .error failure := result then
      failure.rethrow appender.shared.services

private def requestClose
    (shared : AsyncShared)
    (finalEvents : Array LogEvent)
    (suppression : SuppressionSnapshot) : IO Bool :=
  shared.state.atomically do
    let state ← get
    if state.phase == .open then
      let suppression ← shared.suppressionSnapshot suppression
      set {
        state with
        phase := .closing
        quiescing := true
        terminalBatch := { events := finalEvents, suppression }
        counters := {
          state.counters with
          terminalAdmitted := state.counters.terminalAdmitted + finalEvents.size
        }
      }
      liftM shared.spaceAvailable.notifyAll
      liftM shared.workAvailable.notifyAll
      pure true
    else
      pure false

private def beginFailure (appender : AsyncAppender) (error : IO.Error)
    (suppression : SuppressionSnapshot) : IO Bool :=
  appender.shared.state.atomically do
    let state ← get
    if state.phase == .open then
      -- Failure owns the same terminal handoff as close, with no final events.
      let suppression ← Internal.captureLifecycleSuppression appender.shared.services
        appender.shared.child suppression (terminal := true)
      set {
        state with
        phase := .closing
        quiescing := true
        terminalBatch := { suppression }
        queue := queueFromList (.failure error :: state.queue.toArray.toList)
      }
      liftM appender.shared.spaceAvailable.notifyAll
      liftM appender.shared.workAvailable.notifyAll
      pure true
    else
      pure false

/-- Make blocking admission prompt without releasing the owned child.

Ordinary direct offers are rejected after this operation. Events already owned
by an enclosing appender or runtime retain their drain path through the started
appender view. -/
def AsyncAppender.quiesce (appender : AsyncAppender) : IO Unit :=
  Internal.withLifecycleSuppression appender.shared.services appender.shared.child fun _ =>
    quiesceShared appender.shared

/-- Request a supervised terminal worker failure.

When this call wins the lifecycle transition, ordinary admission is fenced,
blocked admission is quiesced, pending queue work is discarded by the exact
worker, queued flush barriers receive `error`, and the child is retired once. The
resulting failure is replayed by `flush` and `close`. This explicit seam is also
useful for deterministic supervisor tests. -/
def AsyncAppender.requestFailure
    (appender : AsyncAppender)
    (error : IO.Error) : IO Bool :=
  Internal.withLifecycleSuppression appender.shared.services appender.shared.child
      (terminal := true) fun suppression => do
    let ownsFailure ← beginFailure appender error suppression
    if ownsFailure then
      quiesceShared appender.shared
    pure ownsFailure

private def AsyncAppender.closeWithSnapshot (appender : AsyncAppender)
    (finalEvents : Array LogEvent) (initial : SuppressionSnapshot) : IO Unit :=
  Internal.withLifecycleSuppression appender.shared.services appender.shared.child
      (initial := initial) (terminal := true) fun suppression => do
    if ← requestClose appender.shared finalEvents suppression then
      -- The worker combines both outcomes before the caller replays any failure.
      startQuiescence appender.shared
    let closeResult ← awaitBarrier appender.shared.closeResult
    let workerResult ← IO.wait appender.worker
    match closeResult, workerResult with
    | .error failure, _ => failure.rethrow appender.shared.services
    | .ok (), .error error => (Internal.LifecycleFailure.ofError error).rethrow appender.shared.services
    | .ok (), .ok () => pure ()

/-- Atomically fence ordinary admission, retain an owner-only terminal batch,
drain normal work, retire the child with that batch, and join the exact worker.

Terminal records bypass this appender's normal capacity and overflow policy.
Passing them through the child's terminal lifecycle operation also composes
without blocking when asynchronous appenders are nested. -/
def AsyncAppender.closeAfter
    (appender : AsyncAppender)
    (finalEvents : Array LogEvent) : IO Unit :=
  appender.closeWithSnapshot finalEvents .empty

/-- Fence admission, drain queued events, retire the child, and join the exact worker. -/
def AsyncAppender.close (appender : AsyncAppender) : IO Unit :=
  appender.closeAfter #[]

/-- Read one coherent statistics and lifecycle snapshot. -/
def AsyncAppender.stats (appender : AsyncAppender) : IO AsyncStats :=
  appender.shared.state.atomically do
    let state ← get
    pure {
      phase := state.phase
      quiescing := state.quiescing
      queued := state.queuedEvents
      queuedTerminal := state.terminalBatch.events.size
      pendingFlushes := (queuedBarriers state.queue).length
      offered := state.counters.offered
      admitted := state.counters.admitted
      terminalAdmitted := state.counters.terminalAdmitted
      delivered := state.counters.delivered
      terminalDelivered := state.counters.terminalDelivered
      droppedNewest := state.counters.droppedNewest
      droppedOldest := state.counters.droppedOldest
      discardedOnFailure := state.counters.discardedOnFailure
      rejected := state.counters.rejected
      appendFailures := state.counters.appendFailures
      flushFailures := state.counters.flushFailures
      closeFailures := state.counters.closeFailures
    }

private def admissionFailure (name : String) : Admission → Option IO.Error
  | .rejected phase => some <| IO.userError s!"asynchronous appender {name} rejected event in {repr phase} phase"
  | .quiesced => some <| IO.userError s!"asynchronous appender {name} rejected an ordinary event while quiescing"
  | .admitted | .droppedNewest | .admittedAfterDropOldest => none

private def appendWithOwnership (appender : AsyncAppender) (alreadyOwned : Bool)
    (event : LogEvent) : IO Unit := do
  let admission ← offerWithOwnership appender event alreadyOwned
  if let some error := admissionFailure appender.name admission then throw error

/-- Offer an ordinary event, throwing on quiescence or closed admission.
Use `offer` to distinguish overflow drops from successful admission. -/
def AsyncAppender.append (appender : AsyncAppender) (event : LogEvent) : IO Unit :=
  appender.shared.services.withForwardedSuppression appender.shared.child <|
    appendWithOwnership appender false event

/-- View the asynchronous handle as a standard started appender. -/
def AsyncAppender.asStarted (appender : AsyncAppender) : StartedAppender :=
  ({
    name := appender.name
    append := appendWithOwnership appender true
    flush := appender.flush
    quiesce := appender.quiesce
    close := appender.close
  } : StartedAppender)
    |> Internal.withTerminalSnapshot appender.closeWithSnapshot
    |> Internal.withRetirement appender.shared.releaseLinks
    |>.withDiagnosticGuards appender.shared.services

/-- Decorate an appender specification with bounded asynchronous delivery. -/
def AppenderSpec.async
    (spec : AppenderSpec)
    (options : AsyncOptions := {}) : AppenderSpec :=
  (spec.withValidation options.validate).mapStarted fun services child => do
    return (← AsyncAppender.start child services options).asStarted

end Runtime
end Loggers
