import Std.Data.HashMap.Basic
import Std.Sync.Mutex
import Loggers.Format
import Loggers.Runtime.Filter

namespace Loggers
namespace Runtime

/-- Runtime operation associated with an observational diagnostic. -/
inductive DiagnosticOperation where
  | startup
  | append
  | flush
  | close
deriving Repr, BEq, DecidableEq, Inhabited

/-- A failure observed by logging infrastructure itself. -/
structure Diagnostic where
  component : String
  operation : DiagnosticOperation
  message : String
deriving Repr, BEq, Inhabited

private inductive DiagnosticGuard where
  | fallback
  | owner (id : Nat)
  | appender (id : Nat)
deriving BEq, Hashable

private def fallbackDiagnosticGuard : DiagnosticGuard := .fallback

-- Appender identities distinguish submitting views. Only independently
-- activated owners need edges in the shared suppression graph.
private def DiagnosticGuard.isOwner (guard : DiagnosticGuard) : Bool :=
  guard matches .owner _

-- Rendering can lose both the constructor and parts of the OS error.
private def ioErrorEq (a b : IO.Error) : Bool :=
  match a, b with
  | .alreadyExists f c d, .alreadyExists f' c' d'
  | .invalidArgument f c d, .invalidArgument f' c' d'
  | .permissionDenied f c d, .permissionDenied f' c' d'
  | .resourceExhausted f c d, .resourceExhausted f' c' d'
  | .inappropriateType f c d, .inappropriateType f' c' d'
  | .noSuchThing f c d, .noSuchThing f' c' d' => f == f' && c == c' && d == d'
  | .interrupted f c d, .interrupted f' c' d'
  | .noFileOrDirectory f c d, .noFileOrDirectory f' c' d' => f == f' && c == c' && d == d'
  | .otherError c d, .otherError c' d'
  | .resourceBusy c d, .resourceBusy c' d'
  | .resourceVanished c d, .resourceVanished c' d'
  | .unsupportedOperation c d, .unsupportedOperation c' d'
  | .hardwareFault c d, .hardwareFault c' d'
  | .unsatisfiedConstraints c d, .unsatisfiedConstraints c' d'
  | .illegalOperation c d, .illegalOperation c' d'
  | .protocolError c d, .protocolError c' d'
  | .timeExpired c d, .timeExpired c' d' => c == c' && d == d'
  | .unexpectedEof, .unexpectedEof => true
  | .userError msg, .userError msg' => msg == msg'
  | _, _ => false

-- Keep guard IDs distinct when composing trees so each scope holds each ID once.
private def mergeDiagnosticGuards (guards additional : List DiagnosticGuard) : List DiagnosticGuard :=
  additional.foldl (fun acc guard => acc.insert guard) guards

-- Capture the reporting tree while the report is live. Replaying a failure
-- through a different view must not give new guards ownership of its reports.
private abbrev ExplicitReports := List (List DiagnosticGuard × Diagnostic)

private def mergeReports (reports additional : ExplicitReports) : ExplicitReports :=
  additional.foldl (fun acc report => acc.insert report) reports

-- Reports already carry their owners. Only the independent suppression
-- decisions need a separate entry per guard.
private abbrev ParallelEntry := DiagnosticGuard × Bool

-- A view can expire between a failure and its replay. Only common participants
-- inherit suppression, but every participant must supersede its prior decision.
private structure FailureDisposition where
  suppressed : Bool
  -- One token orders all probes of a rethrow or fresh guarded failure.
  -- Zero denotes a decision without a source token.
  replayToken : Nat := 0
  -- Cached reports travel with this error and expire with its replay.
  explicitReports : ExplicitReports := []
  -- Independent guards without a live recipient travel with the same replay.
  parallel : List ParallelEntry := []
  -- A reportable copy sent to a partial participant retains the guards
  -- whose suppressed decision must survive its rethrow.
  commonGuards : List DiagnosticGuard := []
  allGuards : List DiagnosticGuard := []
  -- Historical probes and peers added by expansion speak only for themselves,
  -- even after a forwarding or reporting observer assigns a new token.
  frozen : List DiagnosticGuard := []
  -- A projection can lose sight of a temporary peer. Remember its identity
  -- only for overlap checks, independently of suppression decisions.
  coParticipants : List DiagnosticGuard := []

-- Keep the decision and its provenance together until a single source
-- has won for each guard. A link can introduce a conflicting peer decision.
private structure GuardDecision where
  id : DiagnosticGuard
  quiet : Bool
  frozen : Bool

private def FailureDisposition.decision (d : FailureDisposition) (id : DiagnosticGuard) : GuardDecision :=
  ⟨id, d.commonGuards.contains id || d.parallel.lookup id == some true, d.frozen.contains id⟩

private def FailureDisposition.parallelDecisions (d : FailureDisposition) : List GuardDecision :=
  d.parallel.map fun (id, quiet) => ⟨id, quiet, d.frozen.contains id⟩

private def FailureDisposition.decisions (d : FailureDisposition) : List GuardDecision :=
  d.allGuards.map d.decision ++ d.parallelDecisions

private def FailureDisposition.participants (d : FailureDisposition) : List DiagnosticGuard :=
  mergeDiagnosticGuards d.coParticipants (d.allGuards ++ d.parallel.map Prod.fst)

-- Primary decisions take precedence. For independent guards the first
-- direct or carried decision wins, including its frozen status.
private def FailureDisposition.withDecisions (d : FailureDisposition)
    (primary newer : List GuardDecision) : FailureDisposition :=
  let allGuards := primary.map (·.id)
  let parallel := (newer ++ d.parallelDecisions).eraseDupsBy (·.id == ·.id)
  let parallel := parallel.filter fun entry => !allGuards.contains entry.id
  { d with
    allGuards
    commonGuards := (primary.filter (·.quiet)).map (·.id)
    parallel := parallel.map fun entry => (entry.id, entry.quiet)
    frozen := ((primary ++ parallel).filter (·.frozen)).map (·.id) }

private def FailureDisposition.withParallel (d : FailureDisposition)
    (newer : List GuardDecision) : FailureDisposition :=
  if newer.isEmpty then d else d.withDecisions (d.allGuards.map d.decision) newer

private def FailureDisposition.inheritAuxiliary (d : FailureDisposition)
    (others : List FailureDisposition) : FailureDisposition :=
  { d with
    explicitReports := others.foldl (init := d.explicitReports) fun acc other =>
      mergeReports acc other.explicitReports
    coParticipants := others.foldl (init := d.coParticipants) fun acc other =>
      mergeDiagnosticGuards acc other.coParticipants }

private def FailureDisposition.withGuards (d : FailureDisposition)
    (guards : List DiagnosticGuard) : FailureDisposition :=
  -- A later view can add new participants, but cannot change which of the
  -- original participants observed every failed step.
  let fresh := guards.filter fun guard => !d.allGuards.contains guard
  let defaultSuppressed := d.suppressed &&
    (d.allGuards.isEmpty || d.commonGuards.any (!d.frozen.contains ·))
  let common := fresh.filter fun id => (d.parallel.lookup id).getD defaultSuppressed
  { d with
    commonGuards := common ++ d.commonGuards
    allGuards := fresh ++ d.allGuards
    parallel := d.parallel.filter fun (id, _) => !fresh.contains id }

private def FailureDisposition.withClaim (d : FailureDisposition)
    (peers : List DiagnosticGuard) (claimed : Bool) : FailureDisposition :=
  -- A live claim covers this component in addition to the guards that
  -- suppressed every step. Other partial participants stay reportable.
  if claimed then
    { d with
      suppressed := true
      frozen := d.frozen.filter (!peers.contains ·)
      allGuards := mergeDiagnosticGuards d.allGuards peers
      commonGuards := mergeDiagnosticGuards d.commonGuards peers
      parallel := d.parallel.filter fun (id, _) => !peers.contains id }
  else d

private structure ProbeReplay where
  parent : Nat
  guards : List DiagnosticGuard
  disposition : FailureDisposition

private def ProbeReplay.covers (replay : ProbeReplay) (id : DiagnosticGuard) : Bool :=
  replay.guards.contains id && replay.disposition.allGuards.contains id

-- Direct probes refresh historical participants, never the receiving
-- observer's own decision. Keep all other guards independent, including
-- those seen only by a probe outside a reporting observer.
private def FailureDisposition.reconcile (d : FailureDisposition)
    (guards : List DiagnosticGuard) (replays : List ProbeReplay)
    (linked : List DiagnosticGuard := []) : FailureDisposition :=
  if replays.isEmpty then d else
  let direct := replays.flatMap fun r =>
    (r.guards.filter r.covers).map r.disposition.decision
  let directFor id := direct.find? (·.id == id)
  -- A frozen probe speaks for itself even if expansion added its guard
  -- to this view. Keep it independent of the receiving observer's tree.
  let linked := linked.filter fun id => (directFor id).any (!·.frozen)
  let primary := (mergeDiagnosticGuards d.allGuards linked).filterMap fun id =>
    if guards.contains id then some (d.decision id) else
    match directFor id with
    | some entry => if entry.frozen then none else some entry
    | none => some (d.decision id)
  let sources := replays.map (·.disposition)
  let carried := sources.flatMap (·.decisions)
  (d.inheritAuxiliary sources).withDecisions primary (direct ++ carried)

private def FailureDisposition.combine (a b : FailureDisposition) (sameError : Bool) : FailureDisposition :=
  -- A guard can be a primary participant in one step and independent in
  -- another. It must have suppressed both steps to suppress the result.
  let allGuards := mergeDiagnosticGuards a.allGuards b.allGuards
  let independent := mergeDiagnosticGuards (a.parallel.map Prod.fst) (b.parallel.map Prod.fst)
  let common id := (a.decision id).quiet && (b.decision id).quiet
  -- A common suppression depends on both steps. Only an unfrozen
  -- reportable decision can independently make the result reportable.
  let unfrozenReportable (d : FailureDisposition) id := !d.frozen.contains id &&
    ((d.allGuards.contains id && !d.commonGuards.contains id) || d.parallel.lookup id == some false)
  { suppressed := a.suppressed && b.suppressed
    replayToken := max a.replayToken b.replayToken
    frozen := (mergeDiagnosticGuards a.frozen b.frozen).filter fun id =>
      !unfrozenReportable a id && !unfrozenReportable b id
    explicitReports := if sameError then mergeReports a.explicitReports b.explicitReports
      else a.explicitReports
    coParticipants := mergeDiagnosticGuards a.participants b.participants
    commonGuards := allGuards.filter common
    allGuards
    parallel := independent.filterMap fun id => if allGuards.contains id then none else some (id, common id) }

private structure FailureObserver where
  token : Nat
  scope : Internal.ReplayScope
  guards : List DiagnosticGuard
  parallelProbe : Bool := false
  parentToken? : Option Nat := none
  triggered : Bool := false
  replays : List (IO.Error × FailureDisposition) := []
  -- Only direct reports made while this observer is live in this scope.
  explicitReports : ExplicitReports := []

private def FailureObserver.observes (observer : FailureObserver) (scope : Internal.ReplayScope)
    (peers : List DiagnosticGuard) : Bool :=
  observer.scope == scope && observer.guards.any peers.contains

private def FailureObserver.disposition (observer : FailureObserver) (error : IO.Error)
    (source? : Option Nat := none) : FailureDisposition :=
  let replay? := observer.replays.find? fun (e, d) =>
    source?.all (· == d.replayToken) && ioErrorEq e error
  let d := (replay?.map Prod.snd).getD { suppressed := false }
  let d := { d with explicitReports := mergeReports d.explicitReports observer.explicitReports }
  d.withClaim observer.guards observer.triggered

-- A frame receives exactly one complete disposition per throw. Structural
-- equality selects the entry to replace, never metadata to inherit.
private def FailureObserver.recordReplay (observer : FailureObserver) (replayToken : Nat)
    (error : IO.Error) (d : FailureDisposition) : FailureObserver :=
  let rest := observer.replays.filter fun (e, _) => !ioErrorEq e error
  { observer with replays := (error, { d with replayToken }) :: rest }

private abbrev GuardCounts := Std.HashMap DiagnosticGuard Nat

/-- A deferred request retains the participating guards and the origin of
each claim, even after the original claim and its temporary links expire. -/
structure SuppressionSnapshot where
  private mk ::
  private hooks : List DiagnosticGuard := []
  private explicit : List DiagnosticGuard := []
  -- A wrapped worker can deliver after its caller returns. These IDs convey
  -- the calling view, without asserting that suppression was active.
  private view : List DiagnosticGuard := []

def SuppressionSnapshot.empty : SuppressionSnapshot := {}

def SuppressionSnapshot.isEmpty (snapshot : SuppressionSnapshot) : Bool :=
  snapshot.hooks.isEmpty && snapshot.explicit.isEmpty

private structure DiagnosticLink where
  token : Nat
  peer : DiagnosticGuard

private structure ActiveView where
  token : Nat
  guards : List DiagnosticGuard
  -- Only the submitting appender's view travels to a worker.
  appender : List DiagnosticGuard
  -- The next call enters a directly wrapped guard layer.
  handoff : Bool := false
  -- An independent call hides enclosing views even from unrelated owners.
  shadow : Bool := false

-- A worker reporting during a route also claims the activated route owner.
-- This is a hook claim only. It never links siblings or shares explicit claims.
private structure DeliveryRoute where
  token : Nat
  owners : List DiagnosticGuard
  children : List DiagnosticGuard

private structure DiagnosticState where
  nextId : Nat := 1
  nextToken : Nat := 1
  hooks : GuardCounts := {}
  explicit : GuardCounts := {}
  -- Pending terminal hooks belong to the forwarding thread. Explicit claims
  -- and view links already span the callback, including any worker join.
  deliveryContexts : Std.HashMap UInt64 (List DiagnosticGuard) := {}
  -- Every live composition and overlapping call owns a distinct link token.
  links : Std.HashMap DiagnosticGuard (List DiagnosticLink) := {}
  -- Only the submitting thread's appender views are inheritable by queued work.
  activeViews : Std.HashMap UInt64 (List ActiveView) := {}
  routes : List DeliveryRoute := []
  observers : List FailureObserver := []
deriving Nonempty

-- Leaf lock. Queue admission may already hold its own lock. Never acquire
-- another lock or invoke a hook, appender or application action under this one.
private initialize diagnosticLock : Std.Mutex DiagnosticState ← Std.Mutex.new {}

private def freshDiagnosticId : BaseIO Nat :=
  diagnosticLock.atomically do
    modifyGet fun state => (state.nextId, { state with nextId := state.nextId + 1 })

/-- Test support for counting live directed edges, including overlapping calls. -/
def _root_.Loggers.Internal.diagnosticLinkCount : BaseIO Nat :=
  diagnosticLock.atomically do
    return (← get).links.fold (fun count _ edges => count + edges.length) 0

/-- Test support for checking that all submitting threads retired their views. -/
def _root_.Loggers.Internal.diagnosticViewsEmpty : BaseIO Bool :=
  diagnosticLock.atomically do
    let state ← get
    return state.activeViews.isEmpty && state.routes.isEmpty

/-- Test support for checking that all failure observers have retired. -/
def _root_.Loggers.Internal.diagnosticObserversEmpty : BaseIO Bool :=
  diagnosticLock.atomically do
    return (← get).observers.isEmpty

private partial def DiagnosticState.expand (state : DiagnosticState)
    (pending : List DiagnosticGuard) (seen : List DiagnosticGuard := []) : List DiagnosticGuard :=
  match pending with
  | [] => seen
  | guard :: rest =>
      if seen.contains guard then state.expand rest seen
      else
        let peers := state.links.getD guard []
        state.expand (peers.foldl (fun acc edge => edge.peer :: acc) rest) (guard :: seen)

private def DiagnosticState.active (state : DiagnosticState) (guard : DiagnosticGuard) : Bool :=
  state.hooks.contains guard || state.explicit.contains guard

-- The process fallback can reach only this thread's current owners. There
-- is no reverse path from an activated guard into the fallback.
private def DiagnosticState.expandForTid (state : DiagnosticState) (tid : UInt64)
    (guards : List DiagnosticGuard) (blocked : List DiagnosticGuard := []) : List DiagnosticGuard := Id.run do
  let mut pending := guards
  if guards.contains fallbackDiagnosticGuard && !blocked.contains fallbackDiagnosticGuard then
    for view in state.activeViews.getD tid [] do
      if view.guards.contains fallbackDiagnosticGuard then
        pending := mergeDiagnosticGuards pending view.guards
  -- Seed the traversal with blocked guards so it cannot expand through them.
  let peers := state.expand pending blocked
  return if blocked.isEmpty then peers else peers.filter fun guard => !blocked.contains guard

private def DiagnosticState.suppressed (state : DiagnosticState) (tid : UInt64)
    (guards : List DiagnosticGuard) : Bool :=
  !(state.hooks.isEmpty && state.explicit.isEmpty) && (state.expandForTid tid guards).any state.active

private def DiagnosticState.explicitlySuppressed (state : DiagnosticState) (tid : UInt64)
    (guards : List DiagnosticGuard) : Bool :=
  !state.explicit.isEmpty && (state.expandForTid tid guards).any state.explicit.contains

private def appenderGuards (guards : List DiagnosticGuard) : List DiagnosticGuard :=
  guards.filter (· matches .appender _)

-- A wrapper can own several appender identities. A sibling shadows the
-- wrapper even if it lacks another guard requested by the caller.
private def DiagnosticState.submittingView (state : DiagnosticState) (tid : UInt64)
    (guards : List DiagnosticGuard) (deferred : Bool := false)
    (view? : Option (List DiagnosticGuard) := none) (allowHandoff : Bool := false) :
    List DiagnosticGuard := Id.run do
  if guards.isEmpty && !allowHandoff then return []
  let want? := view?.map appenderGuards
  -- Views are stacked innermost first. An exact match also stops the search,
  -- even though it adds nothing to the caller's snapshot.
  for active in state.activeViews.getD tid [] do
    let ids := if deferred then active.appender else active.guards
    if let some want := want? then
      -- Shared owner guards cannot identify a sibling. Only the immediate
      -- wrapper can extend an unidentified appender's view.
      if want.isEmpty then
        return if allowHandoff && active.handoff && guards.all ids.contains then ids else []
      let activeAppenders := appenderGuards active.appender
      -- An identified child can see through an unidentified forwarding layer.
      if activeAppenders.isEmpty && !active.shadow then continue
      if !want.all activeAppenders.contains then return []
    if guards.all ids.contains then return if ids.all guards.contains then [] else ids
    if active.shadow then return []
  return []

-- A route may span multiple independently started workers. A live hook on
-- one of them must still protect the caller from recursive logging. This
-- lookup is one-way and never expands a claim through another route.
private def DiagnosticState.routeHooks (state : DiagnosticState)
    (guards : List DiagnosticGuard) : List DiagnosticGuard :=
  state.routes.foldl (init := guards) fun acc route =>
    if route.children.any guards.contains then mergeDiagnosticGuards acc route.owners else acc

-- Lifecycle calls retain only explicit claims. A live hook can also be
-- sampled for a later delivery, but only delivery inherits pending hooks.
private inductive HookCapture where
  | none
  | live
  | delivery
deriving BEq

-- Merge successive samples (e.g. before and after waiting for capacity).
-- A live explicit claim remains observable even when a hook also holds a guard.
private def DiagnosticState.snapshot (state : DiagnosticState) (guards : List DiagnosticGuard)
    (hooks : HookCapture) (tid : UInt64) (initial : SuppressionSnapshot := .empty) :
    SuppressionSnapshot := Id.run do
  let pending := if hooks == .delivery then state.deliveryContexts.getD tid [] else []
  if state.explicit.isEmpty && (hooks == .none || state.hooks.isEmpty) && pending.isEmpty then
    return initial
  -- A bare writer has no guard IDs. Keep the pending IDs intact so each
  -- enclosing observer can test its own tree when the write begins.
  if guards.isEmpty then
    return { initial with hooks := mergeDiagnosticGuards initial.hooks pending }
  let mut result := initial
  for guard in guards do
    let peers := state.expandForTid tid [guard]
    if peers.any state.explicit.contains then
      result := { result with explicit := result.explicit.insert guard }
    if hooks != .none && peers.any (fun id => state.hooks.contains id || pending.contains id) then
      result := { result with hooks := result.hooks.insert guard }
  return result

-- A worker may release its guards before the caller learns of the failure.
-- Explicit suppression spans threads and replay depths. Remember overlap
-- at the time of the claim or link, while peers are visible.
private def DiagnosticState.observeSuppression (state : DiagnosticState)
    (affected : UInt64 → List DiagnosticGuard → Bool) : DiagnosticState :=
  if state.observers.isEmpty || state.explicit.isEmpty then state else
    { state with observers := state.observers.map fun observer =>
        if observer.triggered || !affected observer.scope.tid observer.guards then observer
        else { observer with triggered := true } }

private def retainGuards (counts : GuardCounts) (guards : List DiagnosticGuard) : GuardCounts :=
  guards.foldl (init := counts) fun counts guard =>
    counts.alter guard fun count => some (count.getD 0 + 1)

private def holdGuards (snapshot : SuppressionSnapshot) (notify : Bool := true) :
    Std.AtomicT DiagnosticState IO Unit :=
  modify fun state =>
    let held := { state with
      hooks := retainGuards state.hooks snapshot.hooks
      explicit := retainGuards state.explicit snapshot.explicit }
    if !notify || snapshot.explicit.isEmpty || held.observers.isEmpty then held else
      held.observeSuppression fun tid ids => (held.expandForTid tid ids).any snapshot.explicit.contains

private def releaseGuards (snapshot : SuppressionSnapshot) : Std.AtomicT DiagnosticState IO Unit :=
  let release (counts : GuardCounts) (guards : List DiagnosticGuard) :=
    guards.foldl (init := counts) fun counts guard =>
      counts.alter guard fun
        | some (n + 2) => some (n + 1)
        | _ => none
  modify fun state => { state with
    hooks := release state.hooks snapshot.hooks
    explicit := release state.explicit snapshot.explicit }

private def DiagnosticState.link (state : DiagnosticState) (guards : List DiagnosticGuard)
    (token : Nat) : DiagnosticState := Id.run do
  let head :: peers := guards.filter DiagnosticGuard.isOwner | return state
  let mut links := state.links
  for other in peers do
    links := links.alter head fun entries => some (⟨token, other⟩ :: entries.getD [])
    links := links.alter other fun entries => some (⟨token, head⟩ :: entries.getD [])
  return { state with links }

-- Overlapping handoffs can unlink in either order without disconnecting peers.
private def linkGuards (guards : List DiagnosticGuard)
    (view? : Option (UInt64 × List DiagnosticGuard) := none)
    (routeChildren : List DiagnosticGuard := []) (allowHandoff := false) (handoff := false) :
    Std.AtomicT DiagnosticState IO (Option Nat × List DiagnosticGuard) := do
  -- No view means link-only bookkeeping. An empty destination view still
  -- needs a stack entry to shadow an enclosing call.
  if view?.isNone && routeChildren.isEmpty && !(guards matches _ :: _ :: _) then
    return (none, guards)
  let state ← get
  let token := state.nextToken
  let mut linked := state.link guards token
  let mut ids := guards
  if !routeChildren.isEmpty then
    linked := { linked with routes := ⟨token, guards, routeChildren⟩ :: linked.routes }
  if let some (tid, view) := view? then
    -- Both lookups use the same handoff. Consume it before the callback
    -- so a later sibling cannot reuse it when this view is popped.
    let inherited := state.submittingView tid guards false (some view) allowHandoff
    ids := mergeDiagnosticGuards guards inherited
    let deferred := state.submittingView tid view true (some view) allowHandoff
    let appender := mergeDiagnosticGuards view deferred
    let shadow := !ids.contains fallbackDiagnosticGuard
    let activeViews := linked.activeViews.alter tid fun views =>
      let parents := (views.getD []).modifyHead fun parent => { parent with handoff := false }
      some (⟨token, ids, appender, handoff, shadow⟩ :: parents)
    linked := { linked with activeViews }
  -- Only a newly reachable explicit claim can trigger a waiting observer.
  linked := linked.observeSuppression fun tid ids =>
    !state.explicitlySuppressed tid ids && linked.explicitlySuppressed tid ids
  set { linked with nextToken := token + 1 }
  return (some token, ids)

private def unlinkGuards (guards : List DiagnosticGuard) (token : Nat)
    (tid? : Option UInt64) (state : DiagnosticState) : DiagnosticState :=
  let links := guards.foldl (init := state.links) fun links guard =>
    links.alter guard fun peers =>
      match (peers.getD []).filter (·.token != token) with
      | [] => none
      | rest => some rest
  let activeViews := match tid? with
    | none => state.activeViews
    | some tid => state.activeViews.alter tid fun views =>
        match (views.getD []).filter (·.token != token) with
        | [] => none
        | rest => some rest
  { state with links, activeViews, routes := state.routes.filter (·.token != token) }

-- Transfer the release action to the live owner only on successful startup.
-- Multiple close paths (including atomic close) can race to retire a spec.
private def startLinked (guards : List DiagnosticGuard)
    (start : BaseIO Unit → IO α) : IO α := do
  let (some token, _) ← diagnosticLock.atomically (linkGuards guards) | return ← start (pure ())
  let live ← IO.mkRef true
  let release : BaseIO Unit := diagnosticLock.atomically do
    if ← live.swap false then modify (unlinkGuards guards token none)
  try
    start release
  catch error =>
    release
    throw error

-- Remember inherited fallback participation without storing its ID in the tree.
private inductive ServiceGuards where
  | ordinary (ids : List DiagnosticGuard)
  | fallbackOnDelivery (ids : List DiagnosticGuard)

/-- Services supplied while starting appenders.

Diagnostic hooks are best-effort, nonblocking health observations. They must
not be relied on as a durable event channel. -/
structure RuntimeServices where
  diagnostic : Diagnostic → IO Unit := fun _ => pure ()
  private guardScope : ServiceGuards := .ordinary []
  -- Only a decorator's private services identify operations on its owned child.
  private ownsChild : Bool := false
  -- Only the live acquisition owns the collector. A retained copy of these
  -- services cannot retain guard data or address a later acquisition.
  private startupObserver? : Option Nat := none

private def RuntimeServices.diagnosticGuards (services : RuntimeServices) : List DiagnosticGuard :=
  match services.guardScope with
  | .ordinary ids | .fallbackOnDelivery ids => ids

private def RuntimeServices.usesFallbackOnDelivery (services : RuntimeServices) : Bool :=
  services.guardScope matches .fallbackOnDelivery _

private def RuntimeServices.hasFallbackGuard (services : RuntimeServices) : Bool :=
  services.diagnosticGuards.isEmpty || services.usesFallbackOnDelivery

/-- Install or reuse the single-active diagnostic guard for one runtime tree. -/
def RuntimeServices.activate (services : RuntimeServices) : BaseIO RuntimeServices := do
  if services.diagnosticGuards.isEmpty then
    pure { services with guardScope := .ordinary [.owner (← freshDiagnosticId)] }
  else
    pure services

private def RuntimeServices.forAppender (services : RuntimeServices) : BaseIO RuntimeServices := do
  let owner ← services.activate
  let guards := .appender (← freshDiagnosticId) :: owner.diagnosticGuards
  let scope := if owner.usesFallbackOnDelivery then ServiceGuards.fallbackOnDelivery guards
    else .ordinary guards
  return { owner with guardScope := scope }

private def RuntimeServices.guards (services : RuntimeServices) : List DiagnosticGuard :=
  match services.diagnosticGuards with
  | [] => [fallbackDiagnosticGuard]
  | guards => guards

-- Only a handoff or its admission snapshot includes an inherited fallback.
private def RuntimeServices.scopedGuards (services : RuntimeServices) : List DiagnosticGuard :=
  if services.usesFallbackOnDelivery then services.guards.insert fallbackDiagnosticGuard
  else services.guards

/-- Check the active guards for this service. Use `diagnosticsSuppressedFor`
when queuing work for a child. -/
def RuntimeServices.diagnosticsSuppressed (services : RuntimeServices) : IO Bool := do
  let tid ← IO.getTID
  diagnosticLock.atomically do
    return (← get).suppressed tid services.guards

-- Link and retain explicit claims in one critical section, even for a single
-- guard. Waiting for retirement must never extend a worker's hook.
private def withLinkedGuards (forwardTo : List DiagnosticGuard) (action : List DiagnosticGuard → IO α)
    (view : Option (List DiagnosticGuard) := none) (hooks : HookCapture := .none)
    (capture : List DiagnosticGuard := forwardTo)
    (routeChildren : List DiagnosticGuard := []) (allowHandoff := false) (handoff := false) : IO α := do
  let tid ← IO.getTID
  let (token?, effectiveGuards, held) ← diagnosticLock.atomically do
    let (token?, effectiveGuards) ←
      linkGuards forwardTo (view.map (tid, ·)) routeChildren allowHandoff handoff
    let state ← get
    -- The submitting view can supply a pending fallback hook for this write.
    let held := state.snapshot (mergeDiagnosticGuards capture effectiveGuards) hooks tid
    let held := if routeChildren.any held.hooks.contains then
        { held with hooks := mergeDiagnosticGuards held.hooks forwardTo }
      else held
    -- The link already notified newly affected observers. Pinning the same
    -- suppression for the duration of this call is not a new claim.
    if !held.isEmpty then holdGuards held (notify := false)
    return (token?, effectiveGuards, held)
  if token?.isNone && held.isEmpty then return ← action effectiveGuards
  try
    action effectiveGuards
  finally
    diagnosticLock.atomically do
      if !held.isEmpty then releaseGuards held
      if let some token := token? then modify (unlinkGuards forwardTo token (some tid))

private def SuppressionSnapshot.restore (snapshot : SuppressionSnapshot) (action : IO α)
    (hooks : HookCapture) : IO α := do
  let action := if snapshot.view.isEmpty then action
    else withLinkedGuards snapshot.view (fun _ => action) snapshot.view hooks
  if snapshot.isEmpty then return ← action
  diagnosticLock.atomically (holdGuards snapshot)
  try
    action
  finally
    diagnosticLock.atomically (releaseGuards snapshot)

/-- Each delivery owns both captured claims, even if the original hook is still running. -/
def SuppressionSnapshot.withGuards (snapshot : SuppressionSnapshot) (action : IO α) : IO α :=
  snapshot.restore action .delivery

/-- Reconnect the submitting view for a lifecycle wait without extending
either a captured hook or a hook currently running on a linked worker. -/
def SuppressionSnapshot.withExplicitSuppression (snapshot : SuppressionSnapshot)
    (action : IO α) : IO α :=
  { snapshot with hooks := [] }.restore action .none

-- A custom atomic callback can both forward deliveries and wait for retirement.
-- Stack the hook IDs on this thread until a write or queue admission needs them.
private def SuppressionSnapshot.withDeliveryContext (snapshot : SuppressionSnapshot)
    (action : IO α) : IO α :=
  snapshot.withExplicitSuppression do
    if snapshot.hooks.isEmpty then return ← action
    let tid ← IO.getTID
    let previous ← diagnosticLock.atomically do
      modifyGet fun state =>
        let previous := state.deliveryContexts[tid]?
        let hooks := mergeDiagnosticGuards (previous.getD []) snapshot.hooks
        (previous, { state with deliveryContexts := state.deliveryContexts.insert tid hooks })
    try
      action
    finally
      diagnosticLock.atomically do
        modify fun state => { state with
          deliveryContexts := state.deliveryContexts.alter tid fun _ => previous }

/-- Suppress diagnostics for this owner, including observers already waiting
on its guards. Each overlapping caller owns one reference per guard. -/
def RuntimeServices.withDiagnosticsSuppressed (services : RuntimeServices) (action : IO α) : IO α :=
  SuppressionSnapshot.withGuards { explicit := services.guards } action

private def DiagnosticState.rememberLiveReport (state : DiagnosticState) (scope : Internal.ReplayScope)
    (guards : List DiagnosticGuard) (diagnostic : Diagnostic) : DiagnosticState :=
  { state with observers := state.observers.map fun observer =>
      if observer.observes scope guards then
        { observer with explicitReports := observer.explicitReports.insert (guards, diagnostic) }
      else observer }

-- Decide whether to claim the hook without extending the claim to expired peers.
private def RuntimeServices.tryReport (services : RuntimeServices)
    (diagnostic : Diagnostic) (observer? : Option (Nat × IO.Error) := none)
    (inheritView : Bool := false) (source? : Option Nat := none)
    (replays : List ProbeReplay := []) : IO FailureDisposition := do
  let scope ← Internal.replayScope
  let (claimed?, disposition) ← diagnosticLock.atomically do
    let state ← get
    -- Check the operation's history and claim the hook in one critical section.
    let mut participants := services.guards
    let mut disposition : FailureDisposition := { suppressed := false }
    if let some (token, error) := observer? then
      let some observer := state.observers.find? (·.token == token)
        | return (none, { disposition with suppressed := true })
      participants := observer.guards
      -- Probes describe the earlier throw. A hook active at report time
      -- makes a newer claim on every guard linked to this operation.
      disposition := (observer.disposition error source?).reconcile participants replays
    -- Scoped reports already selected their appender's view. Looking again
    -- after the child returns could pick up an enclosing sibling's fallback.
    let guards := if inheritView then
        mergeDiagnosticGuards participants (state.submittingView scope.tid participants)
      else participants
    let guards := state.routeHooks (state.expandForTid scope.tid guards)
    if guards.any state.active then
      return (none, disposition.withClaim guards true)
    if disposition.suppressed then return (none, disposition)
    -- An identical report covers only this diagnostic. A distinct enclosing
    -- diagnostic for the same failure can still be reported.
    if disposition.explicitReports.any fun (owners, report) =>
        report == diagnostic && (owners.isEmpty || owners.any participants.contains) then
      return (none, disposition)
    -- Deduplicate a child's explicit report in every enclosing observer on
    -- this tree and in this replay scope. Discarded callbacks have their own scope.
    if observer?.isNone then
      modify (·.rememberLiveReport scope guards diagnostic)
    -- New observers and queued work see the active hook. Existing observers
    -- on any thread can still report independent failures after it returns.
    let claim : SuppressionSnapshot := { hooks := guards }
    holdGuards claim
    return (some claim, disposition)
  let some claimed := claimed? | return disposition
  try
    Internal.discardLoggingError (services.diagnostic diagnostic)
  finally
    diagnosticLock.atomically (releaseGuards claimed)
  return disposition

/-- Report an infrastructure failure without propagating hook failures.

While a hook or a deferred diagnostic delivery is active, overlapping reports
from the same tree are dropped. Started components share a tree-local guard.
Unactivated values used directly share a process fallback guard.
Enclosing failure observers on this tree deduplicate an identical diagnostic
only within the same thread and replay depth. -/
def RuntimeServices.report (services : RuntimeServices) (diagnostic : Diagnostic) : IO Unit :=
  discard <| services.tryReport diagnostic (inheritView := true)

/-- Unserialized operations owned by one appender. -/
structure AppenderTarget where
  append : LogEvent → IO Unit
  flush : IO Unit := pure ()
  close : IO Unit := pure ()

/-- An encoded destination used by files and application-defined byte sinks. -/
structure ByteSink where
  write : ByteArray → IO Unit
  flush : IO Unit := pure ()
  close : IO Unit := pure ()

/-- The operations exposed by an acquired appender.

Each implementation owns its concurrency and lifecycle policy. This makes it
possible for decorators with blocking admission to wake producers during close.
`quiesce` must be idempotent and prompt. It fences or wakes blocking admission
without releasing resources, so routes already admitted by an owning runtime
can finish before final close. Blocking decorators must propagate it to their
children and must not fail it.
`close` must fence new admission, drain owned work, flush, release resources,
and be idempotent; callers therefore do not issue a separate final flush. -/
structure StartedAppender where
  name : String
  append : LogEvent → IO Unit
  flush : IO Unit := pure ()
  quiesce : IO Unit := pure ()
  close : IO Unit := pure ()
  -- Terminal dispatch retains the release action even if a callback is replaced.
  private retireLifecycle : BaseIO Unit := pure ()
  private closeAfterImpl? : Option (Array LogEvent → SuppressionSnapshot → IO Unit) := none
  private terminalAppend? : Option (LogEvent → IO Unit) := none
  -- Only activated guards can be inherited by an owner. The fallback is scoped to calls.
  private diagnosticGuards : List DiagnosticGuard := []
  private usesFallbackGuard : Bool := false
  private isGuardWrapped : Bool := false

-- Identified children inherit by appender identity, even after a record
-- update replaces a callback. Only an unidentified wrapper needs a handoff.
private def StartedAppender.needsHandoff (appender : StartedAppender) (delivery := false) : Bool :=
  -- Filters wrap only the write. A bare lifecycle callback cannot consume
  -- a handoff and must not leave one for a sibling it calls.
  (appender.isGuardWrapped || (delivery && appender.terminalAppend?.isSome)) &&
    (appenderGuards appender.diagnosticGuards).isEmpty

-- Filters, terminal writes and step observers can consume a prior handoff.
-- Renew it only at the direct call to the wrapped callback.
private def StartedAppender.forwardCallback (appender : StartedAppender) (action : IO α)
    (guardLayer := false) : IO α := do
  if appender.needsHandoff || (guardLayer && appender.diagnosticGuards.isEmpty) then
    let tid ← IO.getTID
    diagnosticLock.atomically do
      modify fun state => { state with
        activeViews := state.activeViews.modify tid fun views =>
          views.modifyHead fun view => { view with handoff := true } }
  action

private def StartedAppender.scopedDiagnosticGuards (appender : StartedAppender) : List DiagnosticGuard :=
  if appender.usesFallbackGuard then appender.diagnosticGuards.insert fallbackDiagnosticGuard
  else appender.diagnosticGuards

private def captureSuppressionFor (guards : List DiagnosticGuard)
    (initial : SuppressionSnapshot) (hooks : HookCapture) : IO SuppressionSnapshot := do
  let tid ← IO.getTID
  diagnosticLock.atomically do
    let state ← get
    let view := state.submittingView tid guards (deferred := true) (view? := some guards)
    let snapshot := state.snapshot (mergeDiagnosticGuards guards view) hooks tid initial
    return { snapshot with view := mergeDiagnosticGuards initial.view view }

/-- Capture both sides of a deferred delivery without linking their guards. -/
def RuntimeServices.captureSuppression (services : RuntimeServices) (child : StartedAppender)
    (initial : SuppressionSnapshot := .empty) : IO SuppressionSnapshot :=
  captureSuppressionFor (mergeDiagnosticGuards services.scopedGuards child.scopedDiagnosticGuards)
    initial .delivery

-- Sample live hooks as data for later terminal writes, including summaries
-- from an empty batch. The enclosing lifecycle wait must never hold them.
private def captureTerminalSuppressionFor (guards : List DiagnosticGuard)
    (initial : SuppressionSnapshot := .empty) : IO SuppressionSnapshot :=
  captureSuppressionFor guards initial .live

/-- Snapshot explicit claims and the caller's view for a lifecycle operation.
Only a terminal batch needs to remember live hooks for subsequent delivery. -/
def _root_.Loggers.Internal.captureLifecycleSuppression (services : RuntimeServices)
    (child : StartedAppender) (initial : SuppressionSnapshot := .empty) (terminal : Bool := false) :
    IO SuppressionSnapshot :=
  let guards := mergeDiagnosticGuards services.scopedGuards child.scopedDiagnosticGuards
  if terminal then captureTerminalSuppressionFor guards initial
  else captureSuppressionFor guards initial .none

/-- Check both sides of a deferred delivery without linking their guards. -/
def RuntimeServices.diagnosticsSuppressedFor (services : RuntimeServices)
    (child : StartedAppender) : IO Bool := do
  return !(← services.captureSuppression child).isEmpty

-- Never connect independent live compositions through the process fallback.
private def StartedAppender.persistentDiagnosticGuards (appender : StartedAppender)
    (services : RuntimeServices) : List DiagnosticGuard :=
  (mergeDiagnosticGuards services.diagnosticGuards appender.diagnosticGuards).filter
    (· != fallbackDiagnosticGuard)

/-- Retain the child's activated guards without replacing the decorator's hook.
Activation alone does not acquire ownership of the child's lifetime. -/
def RuntimeServices.activateFor (services : RuntimeServices)
    (child : StartedAppender) : BaseIO RuntimeServices := do
  let fallbackOnDelivery := services.usesFallbackOnDelivery || child.usesFallbackGuard
  let guards := child.persistentDiagnosticGuards services
  let owner ← { services with guardScope := .ordinary guards }.activate
  let owner := if fallbackOnDelivery then
      { owner with guardScope := .fallbackOnDelivery owner.diagnosticGuards }
    else owner
  -- A partial decorator can unwind before its spec reports a startup failure.
  -- Extend only that acquisition's observer, including the scoped fallback.
  if let some token := services.startupObserver? then
    diagnosticLock.atomically do
      modify fun state =>
        let observers := state.observers.map fun observer =>
          if observer.token != token then observer else
            let guards := mergeDiagnosticGuards observer.guards owner.scopedGuards
            let triggered := observer.triggered || state.explicitlySuppressed observer.scope.tid guards
            { observer with guards, triggered }
        { state with observers }
  return owner

private def mergeAppenderGuards (guards : List DiagnosticGuard)
    (appenders : Array StartedAppender) : List DiagnosticGuard :=
  appenders.foldl (init := guards) fun acc appender =>
    mergeDiagnosticGuards acc appender.scopedDiagnosticGuards

-- Retain each participant's own claims across a traversal, without connecting
-- siblings. Each individual attempt links just its appender to the services.
private def RuntimeServices.withOperationSnapshot (services : RuntimeServices) (action : IO α)
    (appenders : Array StartedAppender) (hooks : HookCapture) : IO α :=
  let guards := mergeAppenderGuards services.scopedGuards appenders
  let linked := if appenders.isEmpty then guards else services.scopedGuards.erase fallbackDiagnosticGuard
  let children := if hooks == .delivery && appenders.size > 1 && !linked.isEmpty then
      guards.filter fun id => id != fallbackDiagnosticGuard && !linked.contains id
    else []
  let view := if appenders.isEmpty then some guards else none
  withLinkedGuards linked (fun _ => action) view hooks (capture := guards) (routeChildren := children)

/-- Keep a direct operation linked through any replay, even after retirement.
Runtime lifecycle calls retain explicit claims across the entire appender loop. -/
def RuntimeServices.withOperationGuards (services : RuntimeServices) (action : IO α)
    (appenders : Array StartedAppender := #[]) : IO α :=
  services.withOperationSnapshot action appenders .none

/-- Keep explicit claims through a lifecycle call, including when it joins
another owner. Only the delivery path receives the full snapshot as data. -/
def _root_.Loggers.Internal.withLifecycleSuppression (services : RuntimeServices)
    (child : StartedAppender) (action : SuppressionSnapshot → IO α)
    (initial : SuppressionSnapshot := .empty) (terminal : Bool := false) : IO α :=
  let guards := mergeDiagnosticGuards services.scopedGuards child.scopedDiagnosticGuards
  withLinkedGuards guards (view := guards) fun _ => do
    let suppression ← Internal.captureLifecycleSuppression services child initial terminal
    suppression.withExplicitSuppression (child.forwardCallback (action suppression))

-- Keep the merged services local to this call, including any error reporting.
private def RuntimeServices.withScopedGuards (services : RuntimeServices)
    (appenders : Array StartedAppender) (action : RuntimeServices → IO α)
    (delivery := false) : IO α := do
  let guards := mergeAppenderGuards services.scopedGuards appenders
  let tid ← IO.getTID
  -- Only an owning decorator contributes its own identity to a child lookup.
  -- A route can introduce both owners and appender IDs absent from its targets.
  let targetGuards := if appenders.isEmpty || services.ownsChild then guards
    else mergeAppenderGuards [] appenders
  let view? := if appenders.isEmpty then none else some targetGuards
  let view ← diagnosticLock.atomically do
    return (← get).submittingView tid targetGuards (view? := view?)
  -- Linked owners share live claims, but remain distinct replay participants.
  -- Only the fallback needs to be inherited explicitly from this view.
  let inherited := view.contains fallbackDiagnosticGuard
  let guards := if inherited then guards.insert fallbackDiagnosticGuard else guards
  let effective := { services with guardScope := .ordinary guards }
  -- Forward a wrapper's or owning decorator's fallback under the child's
  -- identity. A routing service's own fallback stays local.
  if let #[child] := appenders then
    if inherited || (services.ownsChild && services.hasFallbackGuard) then
      let childView := child.diagnosticGuards.insert fallbackDiagnosticGuard
      return ← withLinkedGuards guards (fun _ => action effective) childView
        (handoff := child.needsHandoff delivery)
  -- Even an observer without a destination must shadow unrelated callers.
  -- Keep routing identities out of the view submitted to a worker.
  withLinkedGuards guards (fun _ => action effective) (some [])

/-- Report with the scoped guards of the services and participating appenders.
Any inherited fallback participates only for the duration of the report. -/
def RuntimeServices.reportFor (services : RuntimeServices)
    (appenders : Array StartedAppender) (diagnostic : Diagnostic) : IO Unit :=
  services.withScopedGuards appenders fun effective => discard <| effective.tryReport diagnostic

private def withObserver (guards : List DiagnosticGuard) (action : Nat → IO α)
    (parallelProbe : Bool := false) (parentToken? : Option Nat := none) : IO α := do
  let scope ← Internal.replayScope
  let token ← diagnosticLock.atomically do
    modifyGet fun state =>
      let token := state.nextToken
      let observer : FailureObserver := {
        token, scope, guards, parallelProbe, parentToken?
        triggered := state.suppressed scope.tid guards }
      (token, { state with nextToken := token + 1, observers := observer :: state.observers })
  try
    action token
  finally
    diagnosticLock.atomically do
      modify fun state => { state with observers := state.observers.filter (·.token != token) }

-- Install probes outermost first, preserving the enclosing observer order.
private def enclosingGuards (scope : Internal.ReplayScope) :
    BaseIO (List (Nat × List DiagnosticGuard)) :=
  diagnosticLock.atomically do
    return (← get).observers.foldl (init := []) fun acc observer =>
      if observer.scope == scope then (observer.token, observer.guards) :: acc else acc

private def RuntimeServices.withSuppressionObserver (services : RuntimeServices)
    (appenders : Array StartedAppender) (action : RuntimeServices → Nat → IO α) : IO α :=
  -- The observer remembers suppression at entry. A waiter must allow the
  -- worker's hook to end before the worker reports independent failures.
  services.withScopedGuards appenders fun effective =>
    withObserver effective.guards (action effective)

private def DiagnosticState.replayTrees (state : DiagnosticState) (tid : UInt64)
    (guards : List DiagnosticGuard) (blocked : List DiagnosticGuard := []) :
    List (List DiagnosticGuard) := Id.run do
  -- Only the fallback can reach its submitting view, so visit it first.
  -- Appender identities travel with their owners and never start another tree.
  let seeds := if guards.contains fallbackDiagnosticGuard then fallbackDiagnosticGuard :: guards
    else guards
  let mut seen := blocked
  let mut trees := []
  for guard in seeds do
    if guard matches .appender _ then continue
    if seen.contains guard then continue
    let tree := state.expandForTid tid [guard] (blocked := blocked)
    seen := tree ++ seen
    trees := tree :: trees
  return trees

-- A replay scope is an innermost-first stack. Each reporting observer
-- shields everything below it. Only the bottom frame consists of multiple
-- probes, with the callback's primary probe installed last (at the head).
-- All recipients share the throw's participants, even when their decisions differ.
private def deliverReplay (scope : Internal.ReplayScope) (error : IO.Error)
    (prepare : DiagnosticState → FailureObserver →
      List DiagnosticGuard × (FailureObserver → Option FailureDisposition)) :
    BaseIO Unit :=
  diagnosticLock.atomically do
    let state ← get
    let some top := state.observers.find? (·.scope == scope) | return
    let (extraCoParticipants, deliver) := prepare state top
    let deliveries := state.observers.filterMap fun o => do
      guard (o.token == top.token || (top.parallelProbe && o.parallelProbe && o.scope == scope))
      let disposition ← deliver o
      return (o.token, disposition)
    -- A temporary link can introduce a guard only in a peer's projection.
    -- Collect every participant before recording the throw on any probe.
    let shared := deliveries.foldl (init := extraCoParticipants) fun acc (_, disp) =>
      mergeDiagnosticGuards acc disp.participants
    let observers := state.observers.map fun o =>
      match deliveries.lookup o.token with
      | some disp => o.recordReplay state.nextToken error { disp with coParticipants := shared }
      | none => o
    set { state with observers, nextToken := state.nextToken + 1 }

-- A frozen decision may be primary on its own probe. Even a replay on that
-- guard must keep its decision independent until a live claim supersedes it.
private def FailureDisposition.forReplay (d : FailureDisposition) : FailureDisposition :=
  if d.frozen.isEmpty then d else
  let own := d.allGuards.filter d.frozen.contains
  let commonGuards := d.commonGuards.filter (!d.frozen.contains ·)
  { d with
    suppressed := d.suppressed && !commonGuards.isEmpty
    allGuards := d.allGuards.filter (!d.frozen.contains ·)
    commonGuards
    parallel := own.map (fun id => (id, d.commonGuards.contains id)) ++ d.parallel }

-- Live paths can pass through frozen guards. Exclude them from the seeds
-- and targets of expansion, keeping their own decisions in singleton trees.
private def DiagnosticState.projectReplay (state : DiagnosticState) (scope : Internal.ReplayScope)
    (guards : List DiagnosticGuard) (orig : FailureDisposition) :
    FailureDisposition × (FailureObserver → Option FailureDisposition) :=
  -- A peer added by this projection gets its own decision, but cannot
  -- carry it across a later link unless a live claim supersedes it.
  let isOrigin (id : DiagnosticGuard) :=
    guards.contains id || orig.allGuards.contains id || (orig.parallel.lookup id).isSome
  let freezeSynthesized (d : FailureDisposition) :=
    let late := (d.allGuards ++ d.parallel.map Prod.fst).filter (!isOrigin ·)
    { d with frozen := late ++ d.frozen }
  let d := orig.forReplay
  let frozen := d.frozen
  let unfrozen (ids : List DiagnosticGuard) :=
    if frozen.isEmpty then ids else ids.filter (!frozen.contains ·)
  let unfrozenTrees (trees : List (List DiagnosticGuard)) :=
    if frozen.isEmpty then trees else (trees.map unfrozen).filter (!·.isEmpty)
  -- A frozen recipient can still lie on a live path from a suppressed
  -- origin, even one carried in parallel. A passive probe is not a recipient.
  let relays := orig.commonGuards.filter fun id => frozen.contains id && guards.contains id
  let d := if relays.isEmpty then d else
    let (quiet, blocked) := (d.decisions.filter (!·.frozen)).partition (·.quiet)
    let trees := state.replayTrees scope.tid (quiet.map (·.id)) (blocked := blocked.map (·.id))
    let reached := (trees.filter fun tree => tree.any relays.contains).flatten
    d.withParallel ((reached.filter (!isOrigin ·)).map fun id => ⟨id, true, false⟩)
  let unfrozenGuards := unfrozen guards
  let linked := unfrozen (state.expandForTid scope.tid (unfrozenGuards ++ d.allGuards))
  let independent := unfrozen (d.parallel.map Prod.fst)
  let trees := unfrozenTrees (state.replayTrees scope.tid independent)
  let (joint, separate) := trees.partition fun tree => tree.any linked.contains
  let d := d.withGuards (independent.filter (linked ++ joint.flatten).contains)
  let excluded := if d.suppressed then d.allGuards.filter (!d.commonGuards.contains ·)
    else d.commonGuards
  let live := unfrozen (state.expandForTid scope.tid unfrozenGuards (blocked := excluded))
  let d := d.withGuards live
  let primary := unfrozen (state.replayTrees scope.tid d.allGuards).flatten
  let covered := if d.suppressed then d.commonGuards else live ++ d.commonGuards
  let partials := unfrozenTrees (state.replayTrees scope.tid d.allGuards (blocked := covered))
  let unfrozenParticipants := unfrozen (guards ++ d.participants)
  let expandedCo := state.expandForTid scope.tid unfrozenParticipants
  let allGuards := mergeDiagnosticGuards d.allGuards primary
  let d := { d with
    coParticipants := mergeDiagnosticGuards d.coParticipants expandedCo
    allGuards, parallel := d.parallel.filter fun (id, _) => !allGuards.contains id }
  let d := d.withParallel ((separate.flatten.filter (d.parallel.lookup · == none)).map fun id =>
    ⟨id, false, false⟩)
  let separate := separate ++ frozen.map (fun id => [id])
  -- Select a decision independently of report ownership. The primary
  -- probe carries the full report list and any decisions with no probe.
  (freezeSynthesized d, fun o => do
    let matchesTree := fun tree => o.observes scope tree
    if matchesTree primary then
      let d := { d with parallel := [], frozen := [], explicitReports := [] }
      if matchesTree d.commonGuards then return freezeSynthesized { d with suppressed := true }
      if !d.suppressed && matchesTree live then return (freezeSynthesized d).withClaim live o.triggered
      let peers := (partials.find? matchesTree).getD (o.guards.filter (!frozen.contains ·))
      let d := { d with suppressed := false }.withGuards peers
      return (freezeSynthesized d).withClaim o.guards o.triggered
    let tree ← separate.find? matchesTree
    let commonGuards := tree.filter fun id => d.parallel.lookup id == some true
    return freezeSynthesized {
      suppressed := matchesTree commonGuards, allGuards := tree, commonGuards
      frozen := tree.filter frozen.contains })

private structure ObservedThrow where
  error : IO.Error
  disposition : FailureDisposition := { suppressed := false }
  latest : List ProbeReplay := []
  historical : List ProbeReplay := []

-- Read all probes together before unwinding. Live reports carry their own
-- owners, independently of which probes received a replay.
private def observedThrow (token : Nat) (error : IO.Error) : BaseIO ObservedThrow :=
  diagnosticLock.atomically do
    let state ← get
    let observers := state.observers
    let some inner := observers.find? (·.token == token) | return { error }
    -- Every delivery reaches the primary probe, even when it only carries
    -- unmatched guards. No auxiliary probe can advance the source token.
    let disposition := inner.disposition error
    let source := disposition.replayToken
    let probes := observers.filterMap fun probe => do
      guard (probe.scope == inner.scope)
      return (← probe.parentToken?, probe)
    let disposition := probes.foldl (init := disposition) fun d (_, probe) =>
      let d := { d with explicitReports := mergeReports d.explicitReports probe.explicitReports }
      -- A fresh throw has no replay to carry an auxiliary claim.
      if source == 0 && probe.triggered then
        d.withParallel (probe.guards.map fun id => ⟨id, true, false⟩)
      else d
    let replays := probes.filterMap fun (parent, probe) => do
      let d := probe.disposition error
      guard (d.replayToken != 0)
      return { parent, guards := probe.guards, disposition := d : ProbeReplay }
    let (latest, older) := replays.partition (·.disposition.replayToken == source)
    -- A temporary link can leave a participant outside either projection.
    -- Compare every older replay against the same set before trimming it.
    let newerParticipants := latest.foldl (init := disposition.participants) fun acc replay =>
      mergeDiagnosticGuards acc replay.disposition.participants
    let historical := older.filterMap fun replay => do
      let d := replay.disposition
      guard (d.participants.any newerParticipants.contains)
      -- Only the probe's own decision survives, never its view of a peer.
      let own := d.allGuards.filter replay.guards.contains
      guard (!own.isEmpty)
      let commonGuards := d.commonGuards.filter own.contains
      return { replay with disposition := {
        suppressed := !commonGuards.isEmpty, replayToken := d.replayToken,
        allGuards := own, commonGuards, frozen := own } }
    let disposition := { disposition with coParticipants := newerParticipants }
    return { error, disposition, latest, historical }

-- An enclosing owner may see a cached failure that the immediate wrapper
-- cannot see. All probes share a single execution of the callback.
private def withCallbackObservers (guards : List DiagnosticGuard)
    (parents : List (Nat × List DiagnosticGuard)) (action : Nat → IO α) : IO α :=
  match parents with
  | [] => withObserver guards action (parallelProbe := true)
  | (token, parent) :: rest =>
    withObserver parent (parallelProbe := true) (parentToken? := some token) fun _ =>
      withCallbackObservers guards rest action

-- Leave the isolated scope before forwarding the error that actually escaped.
private def forwardObservedThrow (guards : List DiagnosticGuard) (action : IO α) : IO α := do
  let scope ← Internal.replayScope
  let parents ← enclosingGuards scope
  let result ← withIsolatedReplays <| withCallbackObservers guards parents fun token => do
    match ← action.toBaseIO with
    | .ok value => return Except.ok value
    | .error error => return Except.error (← observedThrow token error)
  match result with
  | .ok value => return value
  | .error observed =>
    let error := observed.error
    let inner := observed.disposition
    let latest := observed.latest
    let replays := latest ++ observed.historical
    deliverReplay scope error fun state top =>
      let thrown := state.expandForTid scope.tid guards
      let claimed := thrown.any state.active
      let inner := inner.withClaim guards claimed
      -- Resolve each probe's own decision before a carried copy can
      -- expand through links installed while the callback unwound.
      let complete := inner.reconcile guards latest
      let (expanded, project) := state.projectReplay scope guards complete
      -- Carry fresh participants even when no observer matches. Only
      -- recorded decisions may override another probe's own decision.
      let primary : ProbeReplay := {
        parent := top.token, guards := guards.filter inner.allGuards.contains
        disposition := expanded }
      let decide (o : FailureObserver) :=
        let own? := match replays.find? (·.parent == o.token) with
          | some replay =>
            some (replay.disposition.withClaim o.guards (claimed && o.observes scope thrown))
          | none =>
            -- A fresh bare failure needs a decision on every tree. For a
            -- replay, leave unmatched probes alone unless they have a live claim.
            let live := guards.isEmpty && state.suppressed scope.tid o.guards
            if guards.isEmpty && (inner.replayToken == 0 || live) then
              some ((inner.withGuards o.guards).withClaim o.guards live)
            else project o
        if !top.parallelProbe then
          -- A shield without a direct replay is reportable on its own
          -- guards. Carry the mirrored decisions until it actually rethrows.
          let own := own?.getD { suppressed := false, allGuards := o.guards }
          let linked := state.expandForTid scope.tid o.guards
          let linked := if o.observes scope thrown then thrown ++ linked else linked
          some (own.reconcile o.guards (primary :: replays) linked)
        else if o.token == top.token then
          -- Even a wholly unmatched primary belongs to this throw.
          let own := own?.getD { suppressed := false }
          some (own.reconcile o.guards (primary :: latest))
        else own?.map fun d => d.reconcile o.guards (primary :: latest)
      -- The primary carries expired peers. Include all currently linked guards too.
      (expanded.coParticipants, decide)
    throw error

-- Guarded callbacks isolate their replays. A handoff between services
-- only needs an extra observer to carry a scoped fallback on a throw.
private def StartedAppender.runWithAppenderGuards (appender : StartedAppender)
    (action : List DiagnosticGuard → IO α) (forwarded : List DiagnosticGuard := [])
    (hooks : HookCapture := .none)
    (observe : Bool := false) (handoff? : Option Bool := none) : IO α := do
  let view := appender.scopedDiagnosticGuards
  -- A forwarded fallback belongs to this appender's submitting view too.
  let submitted := if forwarded.contains fallbackDiagnosticGuard then view.insert fallbackDiagnosticGuard
    else view
  withLinkedGuards (mergeDiagnosticGuards view forwarded) (view := submitted) (hooks := hooks)
      (allowHandoff := handoff?.isSome) (handoff := handoff?.getD false) fun effective =>
    if !submitted.isEmpty && (observe || submitted.contains fallbackDiagnosticGuard) then
      forwardObservedThrow submitted (action effective)
    else action effective

/-- Carry both sides of a delivery through admission and the child callback.
Even a bare child needs the submitting decorator's view and a fresh decision
if admission throws before the child runs. -/
def RuntimeServices.withForwardedSuppression (services : RuntimeServices)
    (child : StartedAppender) (action : IO α) : IO α :=
  let view := mergeDiagnosticGuards child.scopedDiagnosticGuards services.scopedGuards
  withLinkedGuards view (fun effective => forwardObservedThrow effective action) view .delivery
    (handoff := child.needsHandoff (delivery := true))

private def RuntimeServices.rethrowDisposition (services : RuntimeServices) (error : IO.Error)
    (d : FailureDisposition) : IO α := do
  let scope ← Internal.replayScope
  let guards := services.scopedGuards
  deliverReplay scope error fun state top =>
    let (d, project) := state.projectReplay scope guards d
    -- Only decisions actually delivered to another probe can be omitted
    -- from the primary probe. A reporting observer has no such peers.
    let peers := if !top.parallelProbe then [] else state.observers.filterMap fun o => do
      guard (o.scope == scope && o.parallelProbe && o.token != top.token)
      let disposition ← project o
      return { parent := o.token, guards := o.guards, disposition : ProbeReplay }
    let unmatched := d.decisions.filter fun entry => !peers.any (·.covers entry.id)
    let own := (project top).getD { suppressed := false }
    let main := (own.inheritAuxiliary [d]).withParallel unmatched
    (state.expandForTid scope.tid (guards.filter (!d.frozen.contains ·)), fun o =>
      if o.token == top.token then some main
      else (peers.find? (·.parent == o.token)).map (·.disposition))
  throw error

/-- Pass a cached decision to the innermost reporting observer or the
isolated callback's probes. A replay never claims a guard. -/
def RuntimeServices.rethrowObserved (services : RuntimeServices) (failure : IO.Error × Bool) : IO α :=
  services.rethrowDisposition failure.1 { suppressed := failure.2 }

-- A cached failure retains only error, diagnostic and guard data, never an appender or hook.
structure _root_.Loggers.Internal.LifecycleFailure where
  private mk ::
  private error : IO.Error
  private disposition : FailureDisposition

def _root_.Loggers.Internal.LifecycleFailure.ofError (error : IO.Error) :
    Internal.LifecycleFailure :=
  { error, disposition := { suppressed := false } }

def _root_.Loggers.Internal.workerFailure (services : RuntimeServices) (child : StartedAppender)
    (error : IO.Error) (snapshot : SuppressionSnapshot) : Internal.LifecycleFailure :=
  let guards := mergeDiagnosticGuards services.scopedGuards child.scopedDiagnosticGuards
  let d : FailureDisposition := { suppressed := !snapshot.isEmpty }
  { error, disposition := d.withGuards (mergeDiagnosticGuards guards snapshot.view) }

def _root_.Loggers.Internal.LifecycleFailure.rethrow (failure : Internal.LifecycleFailure)
    (services : RuntimeServices) : IO Unit :=
  services.rethrowDisposition failure.error failure.disposition

-- Every failed step contributes to suppression. Only reports for the
-- retained error can deduplicate a later replay of that error.
def _root_.Loggers.Internal.LifecycleFailure.combine
    (first next : Internal.LifecycleFailure) : Internal.LifecycleFailure :=
  { error := first.error
    disposition := first.disposition.combine next.disposition (ioErrorEq first.error next.error) }

def _root_.Loggers.Internal.attemptWithDisposition (services : RuntimeServices)
    (appenders : Array StartedAppender)
    (action : IO Unit) (report? : Option (String × DiagnosticOperation) := none)
    (message : IO.Error → String := toString) : IO (Option Internal.LifecycleFailure) := do
  -- The caller receives a value and explicitly replays only failures it propagates.
  let parents ← enclosingGuards (← Internal.replayScope)
  let delivery := report?.any (·.2 == .append)
  withIsolatedReplays <| services.withScopedGuards appenders (delivery := delivery) fun effective =>
    -- Cache decisions per guard. An enclosing sibling can share the owner
    -- without sharing its own fallback claim with this operation.
    let extra := parents.flatMap fun (token, guards) =>
      (guards.filter fun guard => !effective.guards.contains guard).map fun guard => (token, [guard])
    withCallbackObservers effective.guards (extra.eraseDupsBy (·.2 == ·.2)) fun token => do
      let .error error ← action.toBaseIO | return none
      let observed ← observedThrow token error
      let latest := observed.latest
      let disposition ← match report? with
        | some (component, operation) => do
            -- Rechecking the primary probe must also retain independent live claims.
            let d ← effective.tryReport { component, operation, message := message error }
              (some (token, error)) (source? := observed.disposition.replayToken) (replays := latest)
            let missing := observed.disposition.parallelDecisions.filter fun entry =>
              (d.parallel.lookup entry.id).isNone
            pure ((d.inheritAuxiliary [observed.disposition]).withParallel missing)
        | none => pure (observed.disposition.reconcile effective.guards latest)
      -- Historical probes supply only their own missing decisions. The
      -- capture and the latest throw take precedence, even for parallel guards.
      let disposition := disposition.withGuards effective.guards
      if observed.historical.isEmpty then return some { error, disposition }
      let historical := observed.historical.map (·.disposition)
      let missing := (historical.flatMap (·.decisions)).filter fun entry =>
        (disposition.parallel.lookup entry.id).isNone
      return some { error, disposition := (disposition.inheritAuxiliary historical).withParallel missing }

def _root_.Loggers.Internal.attemptLifecycle (services : RuntimeServices)
    (appender : StartedAppender) (operation : DiagnosticOperation) (action : IO Unit) :
    IO (Option Internal.LifecycleFailure) :=
  Internal.attemptWithDisposition services #[appender] action (some (appender.name, operation))

private def observedFailure (failure : Internal.LifecycleFailure) : IO.Error × Bool :=
  (failure.error, failure.disposition.suppressed)

/-- Capture the disposition of one operation. A reporting owner can claim
the diagnostic in the same critical section as the suppression check. -/
def RuntimeServices.attemptObserved (services : RuntimeServices) (appenders : Array StartedAppender)
    (action : IO Unit) (report? : Option (String × DiagnosticOperation) := none)
    (message : IO.Error → String := toString) :
    IO (Option (IO.Error × Bool)) := do
  return (← Internal.attemptWithDisposition services appenders action report? message).map observedFailure

def _root_.Loggers.Internal.combineShutdownFailures (component : String)
    (quiesceFailure? closeFailure? : Option Internal.LifecycleFailure) :
    Except Internal.LifecycleFailure Unit :=
  match quiesceFailure?, closeFailure? with
  | none, none => .ok ()
  | some failure, none | none, some failure => .error failure
  | some q, some c =>
      let error := IO.userError <|
        s!"{component} child quiescence failed ({q.error}) and close failed ({c.error})"
      .error { (q.combine c) with error }

-- Compatibility boundary for callers holding only an observed decision.
def combineShutdownFailures (component : String)
    (quiesceFailure? closeFailure? : Option (IO.Error × Bool)) : Except (IO.Error × Bool) Unit :=
  let lift := fun (error, suppressed) =>
    ({ error, disposition := { suppressed } } : Internal.LifecycleFailure)
  (Internal.combineShutdownFailures component (quiesceFailure?.map lift) (closeFailure?.map lift)).mapError
    observedFailure

private def RuntimeServices.withFailureObserver (services : RuntimeServices)
    (appenders : Array StartedAppender) (component : String) (operation : DiagnosticOperation)
    (action : Nat → IO α) (message : IO.Error → String := toString) : IO α := do
  let result : Except (RuntimeServices × IO.Error × FailureDisposition) α ←
    services.withSuppressionObserver appenders fun effective token => do
      match ← (action token).toBaseIO with
      | .ok value => return .ok value
      | .error error =>
        let disposition ← effective.tryReport { component, operation, message := message error }
          (some (token, error))
        return .error (effective, error, disposition)
  -- Only the enclosing observer should receive the disposition of this rethrow.
  match result with
  | .ok value => pure value
  | .error (effective, error, disposition) =>
    effective.rethrowDisposition error disposition

/-- Report a failure unless the operation overlapped suppression on its tree.
Always rethrow the original error. Each call observes only its own lifetime. -/
def RuntimeServices.withFailureReporting (services : RuntimeServices)
    (appenders : Array StartedAppender) (component : String) (operation : DiagnosticOperation)
    (action : IO α) (message : IO.Error → String := toString) : IO α :=
  services.withFailureObserver appenders component operation (fun _ => action) message

/-- Capture suppression during child quiescence for a later replay of its failure. -/
def RuntimeServices.attemptQuiesce (services : RuntimeServices) (child : StartedAppender) :
    IO (Option (IO.Error × Bool)) :=
  { services with ownsChild := true }.attemptObserved #[child] child.quiesce

/-- Keep an idempotent release on the started view even if its terminal hook is replaced. -/
def _root_.Loggers.Internal.withRetirement (release : BaseIO Unit)
    (appender : StartedAppender) : StartedAppender :=
  { appender with retireLifecycle := appender.retireLifecycle *> release }

private def StartedAppender.runWithRetirement (appender : StartedAppender) (action : IO Unit) : IO Unit := do
  try action finally appender.retireLifecycle

private def StartedAppender.closeWithRetirement (appender : StartedAppender)
    (handoff := appender.needsHandoff) : IO Unit :=
  appender.runWithAppenderGuards (fun _ => appender.runWithRetirement appender.close) (observe := true)
    (handoff? := some handoff)

/-- Start a decorator with its owner's guards. If construction fails,
keep the child's scoped guards through cleanup and any secondary diagnostic. -/
def RuntimeServices.withStartupCleanup (services : RuntimeServices)
    (child : StartedAppender) (start : RuntimeServices → IO α) : IO α := do
  let owner ← services.activateFor child
  child.runWithAppenderGuards (forwarded := owner.scopedGuards) fun _ => do
    try
      start owner
    catch error =>
      -- Cleanup can join an already failing worker. Let its active hook finish.
      let cleanup := { owner with ownsChild := true }
      let close := child.forwardCallback child.closeWithRetirement (guardLayer := true)
      discard <| cleanup.attemptObserved #[child] close (some (child.name, .close))
      throw error

/-- Start an owning decorator. Its unique retirement transition must run the
supplied release action even when retiring the child fails. -/
def _root_.Loggers.Internal.startDecorator (services : RuntimeServices) (child : StartedAppender)
    (start : RuntimeServices → BaseIO Unit → IO α) : IO α :=
  services.withStartupCleanup child fun owner =>
    -- Both decorators run this action in their retirement finally block.
    -- A replacement close callback may bypass the child's own release wrapper.
    startLinked (owner.diagnosticGuards.filter DiagnosticGuard.isOwner) fun release => do
      let decorator ← owner.forAppender
      start { decorator with ownsChild := true } (child.retireLifecycle *> release)

-- The delivery view holds pending hooks through the write. A bare write
-- uses the parallel probes to observe each enclosing tree independently.
private def StartedAppender.runGuardedWrite (appender : StartedAppender) (write : IO Unit)
    (handoff : Bool := false) : IO Unit :=
  appender.runWithAppenderGuards (fun guards => forwardObservedThrow guards write) (hooks := .delivery)
    (handoff? := some handoff)

/-- Retain guard identities and link them for the duration of each direct call.
Queued deliveries restore the submitting view, including any scoped fallback. -/
def StartedAppender.withDiagnosticGuards (appender : StartedAppender)
    (services : RuntimeServices) : StartedAppender :=
  let guarded := { appender with
    diagnosticGuards := appender.persistentDiagnosticGuards services
    usesFallbackGuard := appender.usesFallbackGuard || services.hasFallbackGuard }
  let handoff := appender.needsHandoff
  { guarded with
    isGuardWrapped := true
    append := fun event => guarded.runGuardedWrite (appender.append event) (appender.needsHandoff true)
    flush := guarded.runWithAppenderGuards (fun _ => appender.flush) (observe := true)
      (handoff? := some handoff)
    quiesce := guarded.runWithAppenderGuards (fun _ => appender.quiesce) (observe := true)
      (handoff? := some handoff)
    close := guarded.closeWithRetirement handoff }

/-- Pass the delivery snapshot as data to a decorator. Its admission fence
and join must not hold a hook on behalf of the queued records. -/
def _root_.Loggers.Internal.withTerminalSnapshot
    (closeAfter : Array LogEvent → SuppressionSnapshot → IO Unit)
    (appender : StartedAppender) : StartedAppender :=
  { appender with closeAfterImpl? := some closeAfter }

/-- Install an owner-only terminal-batch close implementation.

Decorators with blocking admission use this hook to accept strict final records
and fence ordinary producers in one lifecycle transition. Even an empty batch
carries suppression to summaries generated by the callback. Only delivery
activates a captured hook across threads. Dispatch retires the appender's
lifecycle links regardless of when the hook was installed. -/
def StartedAppender.withTerminalBatch
    (appender : StartedAppender)
    (closeAfter : Array LogEvent → IO Unit) : StartedAppender :=
  Internal.withTerminalSnapshot (appender := appender) fun events suppression =>
    suppression.withDeliveryContext (closeAfter events)

-- Async shutdown reaches this step through closeAfterFor. The duplicate
-- suppressor delivers its own summaries first, then uses the same handoff.
def _root_.Loggers.Internal.closeSequentialChild (child : StartedAppender) : IO Unit :=
  child.forwardCallback child.close

-- Activate pending delivery hooks before creating any step observers. A bare
-- writer's probes can then test each enclosing tree independently.
private def StartedAppender.withTerminalWrite (appender : StartedAppender) (event : LogEvent)
    (observe : List DiagnosticGuard → IO Unit → IO α) : IO α :=
  let write := match appender.terminalAppend? with
    | some append => append event
    | none => appender.forwardCallback (appender.append event)
  appender.runWithAppenderGuards (fun guards => observe guards write) (hooks := .delivery)
    (handoff? := some false)

/-- Append one owner-only record without ordinary filters during sequential
shutdown. Use only when `tryCloseAfter` returns `false`, before calling `close`.
If a write fails, its observer retains suppression after the delivery hook ends. -/
def StartedAppender.appendTerminal (appender : StartedAppender) (event : LogEvent) : IO Unit :=
  appender.withTerminalWrite event forwardObservedThrow

def _root_.Loggers.Internal.appendSequentialChild (child : StartedAppender) (event : LogEvent) : IO Unit :=
  child.forwardCallback (child.appendTerminal event) (guardLayer := true)

-- Preserve the first write error, but let every failed step contribute to
-- the reporting decision, including later writes with an identical error.
private def StartedAppender.closeSequential (appender : StartedAppender)
    (finalEvents : Array LogEvent) (suppression : SuppressionSnapshot) (initial : σ)
    (attempt : σ → IO Unit → IO (Option IO.Error × σ)) : IO (Option IO.Error × σ) := do
  let mut disposition := initial
  let mut first? := none
  for event in finalEvents do
    -- Hand the restored view to each write before its step observer runs.
    let (error?, next) ← suppression.withGuards <| appender.forwardCallback (guardLayer := true) <|
      appender.withTerminalWrite event (fun _ => attempt disposition)
    disposition := next
    first? := first? <|> error?
  let (close?, final) ← attempt disposition (Internal.closeSequentialChild appender)
  if let (some appendError, some closeError) := (first?, close?) then
    let error := IO.userError <|
      s!"appender {appender.name} failed to deliver a terminal record ({appendError}) " ++
      s!"and close ({closeError})"
    return (some error, final)
  return (first? <|> close?, final)

private structure TerminalObserver where
  parent : Nat
  guards : List DiagnosticGuard
  failure? : Option Internal.LifecycleFailure := none

-- The probes share one isolated execution of the step. Retain each probe's
-- reports and decision only when that step fails.
private def observeTerminalStep (step : IO Unit) :
    List TerminalObserver → IO (Option IO.Error × List TerminalObserver)
  | [] => do
      let .error error ← step.toBaseIO | return (none, [])
      return (some error, [])
  | parent :: rest => withObserver parent.guards (parallelProbe := true) fun token => do
      let (error?, rest) ← observeTerminalStep step rest
      let some error := error? | return (none, parent :: rest)
      let parent ← diagnosticLock.atomically do
        let some probe := (← get).observers.find? (·.token == token) | return parent
        let failure : Internal.LifecycleFailure := { error, disposition := probe.disposition error }
        let failure? := Option.merge Internal.LifecycleFailure.combine parent.failure? (some failure)
        return { parent with failure? }
      return (error?, parent :: rest)

private def attemptBareStep (parents : List TerminalObserver) (step : IO Unit) :
    IO (Option IO.Error × List TerminalObserver) :=
  -- Give even a single parent its own probe. The empty primary carries
  -- the latest throw independently of that parent's historical decision.
  let step := if parents.isEmpty then step else forwardObservedThrow [] step
  withIsolatedReplays (observeTerminalStep step parents)

-- A bare atomic hook is one terminal step. Like a sequential shutdown, it
-- can serve several unrelated observers without linking their guards.
private def observeBareShutdown
    (run : List TerminalObserver → IO (Option IO.Error × List TerminalObserver)) : IO Unit := do
  let scope ← Internal.replayScope
  let parents := (← enclosingGuards scope).map fun (parent, guards) => { parent, guards : TerminalObserver }
  let (some error, decisions) ← run parents | return
  -- Probes were installed outermost first. Resolve their own decisions
  -- innermost first, before inheriting any expanded view of another guard.
  let replays : List ProbeReplay := decisions.reverse.filterMap fun probe => do
    let failure ← probe.failure?
    -- An unmatched probe still counts as an unsuppressed step when combining
    -- failures, but cannot replace a prior replay if it missed every step.
    let d := failure.disposition
    guard (d.replayToken != 0 || !d.allGuards.isEmpty)
    let carrier := d.replayToken != 0 && d.allGuards.isEmpty && !d.suppressed
    -- A bare step mirrors its parents. A passive probe is not a live throw.
    let disposition := if carrier then d else d.withGuards (probe.guards.filter (!d.frozen.contains ·))
    return { parent := probe.parent, guards := probe.guards, disposition }
  deliverReplay scope error fun state _ =>
    ([], fun o => do
      let replay ← replays.find? (·.parent == o.token)
      let participants := state.expandForTid scope.tid o.guards
      return replay.disposition.reconcile o.guards replays participants)
  throw error

/-- Forward a terminal batch and its claims to the child that owns delivery. -/
def _root_.Loggers.Internal.tryCloseAfter (appender : StartedAppender)
    (finalEvents : Array LogEvent) (suppression : SuppressionSnapshot) (owned := false) : IO Bool := do
  let some closeAfter := appender.closeAfterImpl? | return false
  let step := appender.runWithRetirement (closeAfter finalEvents suppression)
  let step := if appender.scopedDiagnosticGuards.isEmpty then
      observeBareShutdown fun parents => attemptBareStep parents step
    else step
  let dispatch := appender.runWithAppenderGuards (fun _ => step) (observe := true) (handoff? := some false)
  -- Only an owner has already selected the child whose view should carry
  -- through the atomic layer. Direct calls establish their own view.
  if owned then appender.forwardCallback dispatch (guardLayer := true) else dispatch
  return true

/-- Use an installed atomic terminal-batch close even for an empty batch.
Return `false` without effects when the appender has only the sequential fallback. -/
def StartedAppender.tryCloseAfter
    (appender : StartedAppender)
    (finalEvents : Array LogEvent) : IO Bool := do
  if appender.closeAfterImpl?.isNone then return false
  let suppression ← captureTerminalSuppressionFor appender.scopedDiagnosticGuards
  Internal.tryCloseAfter appender finalEvents suppression

private def StartedAppender.closeAfterWithGuards (appender : StartedAppender)
    (finalEvents : Array LogEvent) (forwarded : List DiagnosticGuard)
    (suppression : SuppressionSnapshot := .empty) : IO Unit :=
  appender.runWithAppenderGuards (forwarded := forwarded) fun _ => do
    let guards := mergeDiagnosticGuards appender.scopedDiagnosticGuards forwarded
    let suppression ← captureTerminalSuppressionFor guards suppression
    -- A bare atomic callback has no primary probe of its own. Observe
    -- the forwarding owner just as we do for each sequential step.
    let atomic := Internal.tryCloseAfter appender finalEvents suppression (owned := true)
    let atomic := if appender.closeAfterImpl?.isSome && appender.scopedDiagnosticGuards.isEmpty &&
        forwarded.any DiagnosticGuard.isOwner then forwardObservedThrow forwarded atomic else atomic
    if ← atomic then return
    suppression.withExplicitSuppression <| appender.runWithRetirement do
      if guards.isEmpty then
        return ← observeBareShutdown fun parents =>
          appender.closeSequential finalEvents .empty parents attemptBareStep
      let services : RuntimeServices := { guardScope := .ordinary guards }
      let attempt := fun prior? step => do
        let some failure ← Internal.attemptWithDisposition services #[] step | return (none, prior?)
        return (some failure.error, Option.merge Internal.LifecycleFailure.combine prior? (some failure))
      let (some error, some failure) ← appender.closeSequential finalEvents suppression none attempt
        | return
      Internal.LifecycleFailure.rethrow { failure with error } services

/-- Deliver final records and close with both the owner's and the child's guards. -/
def RuntimeServices.closeAfterFor (services : RuntimeServices) (child : StartedAppender)
    (events : Array LogEvent) (suppression : SuppressionSnapshot := .empty) : IO Unit :=
  child.closeAfterWithGuards events services.scopedGuards suppression

/-- Deliver owner-supplied final records and close through one lifecycle operation.

The default is a best-effort sequential fallback. An appender without guards
combines failed steps for each tree and passes the result to the innermost
observer. Lifecycle-aware decorators with blocking admission install
an atomic implementation. This operation is owner-only and is called in place
of `close`, never in addition to it. -/
def StartedAppender.closeAfter
    (appender : StartedAppender)
    (finalEvents : Array LogEvent) : IO Unit :=
  appender.closeAfterWithGuards finalEvents []

private structure SerializedState where
  closed : Bool := false
  closeFailure? : Option Internal.LifecycleFailure := none

private def combineFailures (name : String)
    (flush close : Internal.LifecycleFailure) : Internal.LifecycleFailure :=
  let error := IO.userError s!"appender {name} failed to flush ({flush.error}) and close ({close.error})"
  { (flush.combine close) with error }

-- Retain the owner and a distinct identity for this serializer so that only
-- wrappers of this instance can extend its submitting view.
private def StartedAppender.serializedFor
    (services : RuntimeServices)
    (name : String)
    (target : AppenderTarget) : BaseIO StartedAppender := do
  -- The serialized operations only need guard identity, not the acquisition
  -- observer or a diagnostic callback that may retain the whole runtime.
  let services : RuntimeServices := { guardScope := (← services.forAppender).guardScope }
  let state ← Std.Mutex.new ({} : SerializedState)
  let attempt := fun action => Internal.attemptWithDisposition services #[] action
  let replay : Option Internal.LifecycleFailure → IO Unit
    | some failure => failure.rethrow services
    | none => pure ()
  let appender : StartedAppender := {
    name
    append := fun event => state.atomically do
      if (← get).closed then
        throw <| IO.userError s!"appender {name} is closed"
      liftM (target.append event)
    flush := state.atomically do
      let current ← get
      if current.closed then liftM (replay current.closeFailure?)
      else liftM target.flush
    close := state.atomically do
      let current ← get
      if current.closed then return ← liftM (replay current.closeFailure?)
      let flushFailure? ← liftM (attempt target.flush)
      let closeFailure? ← liftM (attempt target.close)
      let failure? := Option.merge (combineFailures name) flushFailure? closeFailure?
      set ({ closed := true, closeFailure? := failure? } : SerializedState)
      liftM (replay failure?)
  }
  -- This boundary isolates open append and flush callbacks and acquires
  -- claims before the mutex wait. Close observes its two steps separately.
  return appender.withDiagnosticGuards services

/-- Wrap raw operations in a serialized, exactly-once lifecycle boundary. -/
def StartedAppender.serialized
    (name : String)
    (target : AppenderTarget) : BaseIO StartedAppender :=
  serializedFor {} name target

/-- Compatibility spelling for constructing a serialized synchronous appender. -/
abbrev StartedAppender.ofTarget := StartedAppender.serialized

/-- Guard a started appender without changing its lifecycle or serialization.

Filters run before ordinary child admission and outside the child's lifecycle
boundary. Owner-only terminal records and records synthesized inside a
decorator bypass this outer filter chain. Filters should be pure, prompt, and
concurrency-safe. An append racing with an unsynchronized direct close may
finish filtering after the child has fenced admission. -/
def StartedAppender.withFilters
    (appender : StartedAppender)
    (filters : Array Filter) : StartedAppender :=
  if filters.isEmpty then appender else
    { appender with
      -- Keep the original write across nested filters without capturing close.
      terminalAppend? := some (Internal.appendSequentialChild appender)
      append := fun event => appender.runGuardedWrite do
        if ← filtersAccept filters event then
          appender.forwardCallback (appender.append event) (guardLayer := appender.terminalAppend?.isSome) }

/-- Guard a started appender with one ordinary-event filter. -/
def StartedAppender.withFilter (appender : StartedAppender) (filter : Filter) : StartedAppender :=
  appender.withFilters #[filter]

/-- A declaration that acquires a complete started appender.

Filters remain declarative so repeated additions retain their source order and
are installed outside any started decorators. -/
structure AppenderSpec where
  private mk ::
  name : String
  private startImpl : RuntimeServices → IO StartedAppender
  private filters : Array Filter := #[]
  /-- First invalid decorator setting, checked before any sink is acquired. -/
  validationError? : Option String := none

/-- Construct a serialized appender from application-defined synchronous operations. -/
def AppenderSpec.custom
    (name : String)
    (acquire : RuntimeServices → IO AppenderTarget) : AppenderSpec :=
  { name, startImpl := fun services => do
      StartedAppender.serializedFor services name (← acquire services) }

/-- Retain a decorator's configuration check through subsequent transformations. -/
def AppenderSpec.withValidation [ToString ε]
    (spec : AppenderSpec) (result : Except ε Unit) : AppenderSpec :=
  match spec.validationError?, result with
  | none, .error error => { spec with validationError? := some (toString error) }
  | _, _ => spec

/-- Guard an appender with an ordered filter chain. -/
def AppenderSpec.withFilters (spec : AppenderSpec) (filters : Array Filter) : AppenderSpec :=
  { spec with filters := spec.filters ++ filters }

/-- Guard an appender with one additional filter. -/
def AppenderSpec.withFilter (spec : AppenderSpec) (filter : Filter) : AppenderSpec :=
  spec.withFilters #[filter]

-- A record update may already contain the entire child chain. Consume each
-- composition once so repeated forwarding does not double the work per layer.
private def StartedAppender.inheritRetirement (decorated child : StartedAppender) :
    BaseIO StartedAppender := do
  let pending ← Std.Mutex.new (decorated.retireLifecycle *> child.retireLifecycle)
  let retire : BaseIO Unit := pending.atomically do
    liftM (← get)
    set (pure () : BaseIO Unit)
  return { decorated with retireLifecycle := retire }

/-- Transform a started child while preserving the configured appender name.

The result retains both lifecycle releases even when the transform constructs
a fresh record or replaces a callback.
If decorator construction fails, the acquired child is closed before the
construction error is rethrown. A secondary close failure is only diagnostic. -/
def AppenderSpec.mapStarted
    (spec : AppenderSpec)
    (transform : RuntimeServices → StartedAppender → IO StartedAppender) : AppenderSpec :=
  { spec with startImpl := fun services => do
    let child ← spec.startImpl services
    services.withStartupCleanup child fun owner => do
      let decorated ← transform owner child
      -- A custom transform can return a fresh record or add its own guards.
      let combined ← owner.activateFor decorated
      let decorated ← decorated.inheritRetirement child
      pure { (decorated.withDiagnosticGuards combined) with name := spec.name }
  }

/-- Alias emphasizing that a started transformation installs a decorator. -/
abbrev AppenderSpec.decorate := AppenderSpec.mapStarted

/-- Acquire a declared appender and install its complete ordered filter chain. -/
def AppenderSpec.start
    (spec : AppenderSpec)
    (services : RuntimeServices) : IO StartedAppender := do
  if let some message := spec.validationError? then
    throw (IO.userError message)
  let services ← services.activate
  let appender ← spec.startImpl services
  let appender := appender.withFilters spec.filters
  -- A custom transformation can introduce an independently activated child.
  -- Keep each layer's once-only release independent of the terminal hook.
  let guards := (appender.persistentDiagnosticGuards services).filter DiagnosticGuard.isOwner
  let _ :: _ :: _ := guards | return appender
  startLinked guards fun release => do
    let appender := Internal.withRetirement release appender
    return { appender with close := appender.closeWithRetirement }

/-- Observe startup with both the acquired prefix and children discovered
while building this spec, even if a decorator fails before returning. -/
def AppenderSpec.startWithFailureReporting (spec : AppenderSpec)
    (services : RuntimeServices) (started : Array StartedAppender) : IO StartedAppender :=
  services.withFailureObserver started spec.name .startup fun token =>
    spec.start { services with startupObserver? := some token }

/-- Construct an application-defined encoded appender. -/
def AppenderSpec.encoded
    (name : String)
    (encoder : Format.Encoder)
    (acquire : RuntimeServices → IO ByteSink) : AppenderSpec :=
  AppenderSpec.custom name fun services => do
    let sink ← acquire services
    pure {
      append := fun event => sink.write (encoder event)
      flush := sink.flush
      close := sink.close
    }

/-- Standard output or standard error. -/
inductive ConsoleTarget where
  | stdout
  | stderr
deriving Repr, BEq, DecidableEq, Inhabited

/-- Construct a console appender and capture its stream when the runtime starts. -/
def AppenderSpec.console
    (name : String)
    (target : ConsoleTarget)
    (layout : Format.Layout) : AppenderSpec :=
  AppenderSpec.custom name fun _ => do
    let stream ← match target with
      | .stdout => IO.getStdout
      | .stderr => IO.getStderr
    pure {
      append := fun event => stream.putStr (layout event)
      flush := stream.flush
    }

/-- Whether a file appender truncates or extends an existing file at startup. -/
inductive FileMode where
  | truncate
  | append
deriving Repr, BEq, DecidableEq, Inhabited

/-- Construct a serialized file appender. -/
def AppenderSpec.file
    (name : String)
    (path : System.FilePath)
    (encoder : Format.Encoder)
    (mode : FileMode := .append) : AppenderSpec :=
  AppenderSpec.encoded name encoder fun _ => do
    let handle ← IO.FS.Handle.mk path <| match mode with
      | .truncate => .write
      | .append => .append
    let handleRef ← IO.mkRef (some handle)
    let withHandle (action : IO.FS.Handle → IO Unit) : IO Unit := do
      match ← handleRef.get with
      | some current => action current
      | none => throw <| IO.userError s!"file appender {name} is closed"
    pure {
      write := fun bytes => withHandle fun current => current.write bytes
      flush := withHandle fun current => current.flush
      close := handleRef.set none
    }

/-- Route an event to every appender, isolating one appender's failure from the rest. -/
def routeEvent
    (services : RuntimeServices)
    (appenders : Array StartedAppender)
    (event : LogEvent) : IO Unit :=
  services.withOperationSnapshot (appenders := appenders) (hooks := .delivery) do
    for appender in appenders do
      discard <| services.attemptObserved #[appender] (appender.append event)
        (some (appender.name, .append))

end Runtime
end Loggers
