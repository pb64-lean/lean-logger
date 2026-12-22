# lean-logger

`lean-logger` is a private, pre-release application-logging library for Lean 4.
It provides typed, scoped diagnostic context and event-local structured fields,
then erases accepted events into a strict representation suitable for filtering,
formatting, synchronous sinks, and bounded asynchronous delivery.

The `0.1.0` module version is a development coordinate, not a compatibility
promise. Public APIs may change before the first stable release.

## Scope

The library is organized into four layers:

- `core` defines levels, structured values, causes, provenance, strict events,
  row-indexed context and fields, scoped operations, and lazy logging syntax;
- `format` provides compact text, JSON, schemas, and compiled pattern layouts;
- `runtime` provides level configuration, filters, appenders, lifecycle,
  bounded asynchronous delivery, and duplicate suppression; and
- `testkit` provides deterministic clocks, capturing sinks, and explicit
  concurrency gates for application tests.

Typed context and event fields are separate namespaces. Fresh static bindings
reject accidental duplicate names, deliberate rebinding is explicit, and typed
values take precedence over values admitted through dynamic boundaries. The
logging forms produce duplicate-free context and field collections. Callers
constructing `LogEvent` literals supply those collections directly.

## Quick start

```lean
import Loggers

open Loggers Loggers.Format Loggers.Runtime

def config : Loggers.LogConfig := {
  root := .info
  overrides := [("App.Storage", .debug)]
  appenders := #[
    (AppenderSpec.console "stderr" .stderr <|
      pattern% "%d{HH:mm:ss.SSS} %-5level %logger [%mdc] %msg %fields%n")
      |>.async { capacity := 1024, overflowPolicy := .block }
  ]
}

def application : Logger [] Unit :=
  pushNew "requestId" "r-42" do
    log! .info "request complete"
      (fields := fields! ["outcome" := "accepted", "durationMs" := (12 : Nat)])

def main : IO Unit :=
  Loggers.run config application
```

The `log!`, `logErr!`, `logFailure!`, and `tapError!` forms defer messages,
causes, context conversion, field construction, clock access, and sink work
until the effective level accepts the event. This includes nested actions such
as `log! .debug "{← describeRequest}"` and `←` in field values. The failure
helpers log only on error. They catch only `IO.Error` from logging to
preserve the original result or exception. A discarded logging error cannot
change whether the runtime reports the original failure, even when both
errors are identical.

Code polymorphic in the carrier `m` that calls `logFailure!`, `logFailureWith`,
or `logFailureNamed` needs `[MonadReplayScope m]`. Lean supplies this instance
for `IO`, standard pure carriers such as `Except`, and their usual transformer
stacks.

The default logger name and provenance come from the lexical call site.
`withLogger` provides an explicit scoped override.

## Typed context and fields

`Logger ρ α` carries a row-indexed context through a reader. `pushNew` adds a
fresh binding for one lexical scope and restores the previous context on every
return path. A repeated name is rejected during elaboration. `rebindMDC` is the
deliberate shadowing operation, and `mdc` performs total typed lookup:

```lean
def audit [HasKey ρ "requestId" String] : Logger ρ Unit := do
  let requestId : String ← mdc "requestId"
  log! .info "auditing {requestId}"
```

`mdc` and `EventFields.get` can skip a binding only when Lean can establish that
its key differs from the requested key. A variable key that might shadow the
requested key prevents lookup through that binding. The three-argument
`HasKey` constraint requires a visible `KeyPath`.

`mdc?` looks up a name at runtime and converts only the selected binding. It
prefers the newest visible typed value and falls back to a dynamic value.

`fields!` constructs a separate fresh typed row consumed by one event. Fields
are not ambient, are not visible through `mdc`, and are never propagated to a
child task or snapshot. A `Secret α` masks its value as `"***"` through the
normal `ToLogValue` conversion path.

Runtime-computed context enters through `withDynMDC` or `mergeDynMDC`;
runtime-computed event facts enter through `EventFields.mergeDynamic`. Static
and dynamic names must be nonempty, at most 128 characters, and contain only
ASCII letters, digits, `_`, `-`, `.`, or `:`. Duplicate input and typed-name
collisions are errors, and typed values always retain precedence.
The `reject`, `preserve`, and `overwrite` policies apply only to collisions
between dynamic sets.

`capture`, `Snapshot.run`, `Snapshot.concurrently`, and `Logger.concurrently`
make task propagation explicit. A raw task or deferred callback has no ambient
inheritance guarantee.

## Trace correlation

`Correlation.mk? traceId spanId (traceFlags := 1)` accepts a 16-byte trace ID,
an 8-byte span ID and a `UInt8` flags byte. Each ID must contain at least one
nonzero byte. `Correlation.fromHex?` accepts exactly 32, 16 and 2 hexadecimal
digits in either case. The flags default to `"01"`. Both constructors return
`Option Correlation`. The accessors `traceIdHex`, `spanIdHex` and `traceFlagsHex`
use lowercase and preserve leading zeros.

```lean
def handle (c : Correlation) : Logger [] Unit :=
  withCorrelation c do
    log! .info "processing request"
```

`currentCorrelation?` reads the innermost binding. Each accepted event captures
it in `LogEvent.correlation?`, which defaults to `none`. Scopes restore the
previous value on return or exception. Snapshots and logger tasks retain the
binding. Changing or clearing diagnostic context leaves it intact. Context
and event fields named `trace_id` or `span_id` have no effect on correlation.
Positional calls to `LogEvent.mk` now take a final `Option Correlation`.

## Formatting

`compactText`, `compactTextLine`, `json`, `jsonLine`, and `jsonBytes` are stable
built-in layouts and encoders. JSON uses a fixed top-level property order,
strict escaping, UTC timestamps, and distinct `context` and `fields` objects.
Correlated events append `trace_id`, `span_id` and `trace_flags` as lowercase
hex strings after `fields`. Uncorrelated events keep their exact JSON bytes.
Finite floats use enough significant decimal digits to round-trip to binary64.
Negative zero encodes as `-0.0`. Non-finite floating-point values encode as `null`.

`pattern%` validates and compiles a literal during elaboration. Its supported
conversions are `%%`, `%n`, `%d`, `%d{...}`, `%level`, `%logger`, `%msg`, `%cause`,
`%X{key}`, `%mdc`, `%field{key}`, and `%fields`, with minimum/maximum widths and
left alignment. Pattern widths are bounded at 4096 characters. Date
specifications are retained in parsed form, so event rendering performs no
pattern parsing. Optional schemas use exact, case-sensitive string equality
at compile time and runtime. They catch misspellings and namespace mistakes
without requiring every event to populate a key.

```lean
def contextSchema := ["requestId", "tenant"]
def fieldSchema := ["outcome", "durationMs"]

def layout : Layout :=
  pattern% (contextSchema := contextSchema) (fieldSchema := fieldSchema)
    "%level %X{requestId} %msg %field{outcome}%n"
```

`Pattern.compile` provides the corresponding validated boundary for patterns
that genuinely arrive at runtime.

## UTF-8 payloads

`Chunking.split? payloadId payloadKind data (maxChunkBytes := 512 * 1024)`
returns an ordered `Option (Array Chunking.Part)`. Supply the ID and kind for
the whole payload. The split takes the longest prefix that fits at each step.
An empty or fitting input produces one part. A zero limit or any scalar that
cannot fit yields `none` for the whole operation.

Use `toLogValue part` to get an object with `payload_id`, `payload_kind`,
zero-based `part_index`, `part_count`, the original UTF-8 size `payload_bytes`,
and `data`. Concatenate the decoded `data` strings in index order. The limit
applies to each part's data before escaping and envelope overhead. For an
encoded body, pass the encoded string and allow space for the surrounding
record. Chunking is an explicit operation. Appenders do not split events.

`Chunking.split?_spec` proves exact reassembly and the byte bound.
`Chunking.split?_isSome` proves that a limit of at least four bytes works
for every input.

## Runtime and lifecycle

Logger thresholds use the longest matching dotted segment prefix. Filters are
effectful and run in declaration order, stopping on `accept` or `deny`; an
all-`neutral` chain accepts. Per-event append failures are observational: they
are sent to a best-effort diagnostic hook while other appenders continue.
The runtime drops recursive and overlapping diagnostics and contains hook
failures. Directly composed decorators share diagnostic suppression even
when they use separate services. Closing a composition releases the links
between those services. A retained handle reconnects its guards for each
call, so a cached failure keeps its original reporting decision. Queued
work carries the submitting appender view's guards through delivery.

While a hook or a suppressed delivery is active, async offers into that tree
from any thread carry suppression through delivery. Each terminal record and
duplicate summary keeps the batch's suppression even if the hook returns
between writes. A custom `withTerminalBatch` callback carries the hook on its
own thread for writes and queue admission, even when an empty batch causes a
child to emit a summary. Between writes, direct reports and independent
cleanup failures can still reach the diagnostic hook.

Flush, quiesce, and close retain explicit `withDiagnosticsSuppressed` claims
from entry through completion. This covers every appender in a runtime flush
or shutdown, including the final flush and close of serialized targets.
If decorator construction fails, the claim also covers child cleanup.
`RuntimeServices.closeAfterFor` carries the owner's explicit fallback through
terminal delivery and retirement, including an empty batch on a worker.
Restoring an explicit claim on a worker also suppresses operations already
in progress on the same tree. Lifecycle waits never extend a hook's lifetime.
Independent trees can still report failures. Hooks should be nonblocking.
Startup and explicit flush or close failures remain visible to their caller.

An appender using the process fallback guard observes its owner's suppression
through the calling thread's view. Each routed append uses its own appender's
guards. Serialized appenders and built-in decorators have distinct identities
even when they share a runtime. Direct decorator calls inherit the innermost
matching view. A fallback view cannot silence an ordinary sibling during a
nested call or claim another runtime's guards on a different thread.
This isolation includes bare destinations reached through a separate route.
Because pure `withDiagnosticGuards` cannot assign fresh identities in safe Lean,
compose custom wrappers that call multiple siblings before applying it, or give
each sibling a distinct identity with `AppenderSpec.start` or `StartedAppender.serialized`.
A newly observed write failure replaces the reporting decision for an earlier
identical error. This includes a direct append rejected before the child
runs, even when a wrapped call already returned the same error.

When several lifecycle steps fail, a guard inherits suppression only if it
participated in every failure and all were suppressed. For other participants,
the combined error replaces any earlier suppression. Serialized targets,
async workers, duplicate suppressors, and runtimes preserve these decisions
on later flush and close calls, even after the original view expires.
Reconnecting a guard through a new wrapper cannot change which failures
it participated in. If a participant reports and rethrows the error, guards
that suppressed every failure keep their decision. Nested guarded callbacks
and atomic terminal batches preserve that decision when the error escapes.
Independent trees keep separate decisions even when they replay identical errors.

An explicit `RuntimeServices.report` lets all active observers on the same tree,
thread, and replay depth deduplicate an identical diagnostic. A replay delivers
all guard decisions and cached reports to the innermost `withFailureReporting`
call, even when it observes a different tree. If that call consumes the error,
outer observers see no replay. If it propagates the error, the decisions and
reports travel together and retain their original owners. Within one observer,
a newer recorded replay of the same error replaces the previous decisions
and cached reports. A raw `throw` alone leaves the previous replay intact.
Errors that merely render alike remain distinct.

Appender filters govern ordinary events entering the configured decorator
tree. Owner-only terminal records and records synthesized inside a decorator
bypass that outer chain so lifecycle and health summaries cannot be filtered
by the component that generated them. Install custom write behavior with
`AppenderSpec.mapStarted` before the filters are applied. Replacing only
`append` on an already filtered appender leaves its terminal behavior intact.
`closeAfter` and both built-in decorators use the atomic hook installed by
`withTerminalBatch` even for an empty batch. Replacing `close` leaves that
hook intact. Without a hook, `tryCloseAfter` returns `false` without writing
or closing, even through nested filters. Sequential shutdown then uses the
unfiltered write and the appender's current `close` callback. Both paths
release lifecycle links even if a replacement callback fails. A fresh record
returned by `mapStarted` retains both its own and the child's lifecycle releases.

For an appender without guards, shutdown combines failures independently for
each guard. One unsuppressed write or close failure makes the combined error
reportable for that guard, even if it suppressed the same error earlier.
Only the innermost reporting frame receives the full set of decisions. If it
discards the error, outer observers keep their original decisions.

A successful guarded append, flush, quiesce, or close also discards any cached
failures it catches during cleanup. This includes atomic `withTerminalBatch`
callbacks even for an empty batch.

`AppenderSpec.custom`, `.encoded`, `.console`, and `.file` create synchronous
appenders. Acquired appenders serialize their own writes. The runtime checks
async and duplicate-suppression options across all appenders before opening
any sinks. Custom decorators can register the same kind of check with
`AppenderSpec.withValidation`. Startup proceeds in declaration order and
unwinds an acquired prefix in reverse on failure. Each started appender
owns an idempotent close result. Lifecycle-aware decorators
fence admission, drain their owned work, flush, and release resources. If both
the application and shutdown fail, the application error remains primary and
the shutdown error is reported diagnostically.

Runtime close first fences new sink calls, invokes each appender's prompt
`quiesce` hook, waits for every route admitted before the fence to traverse all
configured appenders, and only then closes appenders in reverse acquisition
order. A custom decorator that can block admission must propagate `quiesce`
without releasing its child. If it can also produce strict lifecycle-final
records, it must install an atomic terminal close with
`StartedAppender.withTerminalBatch`.

The standard file-handle API has no explicit close operation, so a file
appender stores its handle behind its serialized lifecycle boundary and clears
the final retained reference during close. The descriptor then becomes
eligible for runtime release.

Explicit flush is not a global producer barrier. Runtime close does drain sink
calls that entered before its fence, including calls still evaluating filters,
but it cannot account for application tasks that have not called the sink yet.
Quiesce and join application-owned logging producers first when all of their
intended events must be included. Filters should be pure, prompt, and
concurrency-safe. The bracketed `Loggers.run` entry point likewise assumes its
action joins any logging tasks it owns before returning.

`.async` installs a bounded worker with `block`, `dropNewest`, or `dropOldest`
overflow behavior. It retains and joins the exact worker, preserves FIFO order
among events retained in the queue, drains before close, wakes blocked
producers when admission closes, and exposes coherent admission/failure
statistics through the direct `AsyncAppender` handle. A later `dropOldest`
offer may evict an event whose offer was admitted. Flush barriers protect
earlier queued events from later eviction; if every queued event is protected,
the incoming event is reported as `droppedNewest`. Concurrent producers must
still be synchronized when a flush needs to define a global admission cut.

Use `AsyncAppender.offer` to inspect the admission result, including overflow
drops. `AsyncAppender.append` applies the same overflow policy and throws on
lifecycle rejection. During owner quiescence, `offer` returns `quiesced` and
direct `append` throws. The started-appender path continues admitting records
whose ownership already transferred through an enclosing lifecycle fence.

Final owner records are retained outside the normal capacity budget and
handed to the child through its terminal close operation after normal queued
work, so nested blocking asynchronous appenders make shutdown progress without
dropping or reordering retained records. Normal and terminal admissions and
completions have separate counters. `AsyncAppender.requestFailure` fences
admission, fails queued flush barriers, clears queued work, retires the child,
and makes later flush and close calls replay the same error.

## Duplicate suppression

`.suppressDuplicates` installs a bounded decorator keyed by logger, full
provenance, level, cause summary, and an optional allowlist of stable event
fields. Message text, context, and non-allowlisted event fields do not fragment
the key. Stable fields compare structurally, including nested arrays and
objects. All NaNs compare equal for suppression, and positive and negative
zero share a key. Configuration sets the number of originals allowed in a
timestamp window and the capacity of a deterministic least-recently-used table.

The first denied event emits a suppression-start record. Resumption, eviction,
and close emit summaries with `suppressedCount`; these synthetic records bypass
the suppressor itself. Decisions and counters are atomic, but concurrent child
deliveries can interleave according to the child appender. Flush ordering
therefore requires caller synchronization. Close fences new decisions,
quiesces child admission, waits for all selected delivery attempts, and then
hands close summaries to the child's terminal close operation. An atomic
handoff lets a full lifecycle-aware child retain summaries outside its normal
admission capacity before draining and closing. For a sequential child, the
suppressor reports summary write failures as append diagnostics, increments
`childFailures`, and still closes the child.

## Optional OpenTelemetry integration

The [OpenTelemetry adapter](integrations/otel/README.md) converts strict events
to JSON log bodies with native trace fields. Its `promoteAttributes` list
selects trusted scalar context values for top-level log attributes.
It lives in a separate Bazel module so the root library and Lake project stay
independent of OpenTelemetry and its transports.

## Build and test

Bazel 8.5.0 or Bazelisk and Nix are required for authoritative builds:

```sh
bazel build //...
bazel test //...
```

The root target pattern excludes both nested Bazel modules. Run their tests
from the repository root with

```sh
(cd integration/downstream && bazel test //... --lockfile_mode=error)
./integrations/otel/test.sh
```

The checked-in module lockfile and toolchain declaration make standalone Bazel
builds reproducible. Dependency metadata changes must refresh the lockfile
explicitly with `bazel mod graph --lockfile_mode=update` before ordinary locked
builds resume.

The supported compiler is Lean 4.35.0. All three Bazel modules
register the Nix toolchain from the pinned `rules_lean`
archive at `@rules_lean//nix:toolchain.nix`. Lake uses the same release
through `lean-toolchain` for editor support and compatibility builds.

```sh
lake build
```

Bazel remains the source of truth for target boundaries, tests, and release
correctness.

## Bazel consumption

The complete application-facing library is available at `//:lean_logger` in a
root checkout. Dependency-mode consumers use `@lean-logger//:lean_logger`.
Layer targets are available at:

- `//lean/Loggers:core`
- `//lean/Loggers:format`
- `//lean/Loggers:runtime`
- `//lean/Loggers:testkit`

The `testkit` target is test-only and is intentionally excluded from the
umbrella library.

A dependency-mode root can use the module coordinate `lean-logger` and target
`@lean-logger//:lean_logger`. Until a registry release exists, pin the module to
an immutable authenticated source revision in the consuming root.
Include the `rules_lean` and `lean-common-utils` archive overrides from the
[downstream example](integration/downstream/MODULE.bazel). Bazel applies
overrides only from the root module.
