# Optional OpenTelemetry integration

The standalone Bazel target `//:otel` provides `Loggers.OpenTelemetry` for
the enclosing `lean-logger` checkout. It uses Lean 4.35.0 and depends on
the public logger facade and `OpenTelemetry.Context`. The Errata tests
capture records in memory and round-trip an async delivery through the
OTLP protobuf codec. They require no collector or network service.

Run the tests from the repository root with

```sh
./integrations/otel/test.sh
```

The script checks the module graph and runs the tests against the checked-in
lockfile. [MODULE.bazel](MODULE.bazel) pins the public archives for
`rules_lean`, `lean-common-utils`, `otel-lean`, `grpc-lean` (including both
bundled protobuf modules), `http2-lean`, and `tls13-lean`. Only the root
module can supply overrides. The adapter uses the transport-independent logs API.

Consumers can pin `lean-logger` and `lean_logger_otel_integration` with two
`archive_override` entries using the same archive URL and integrity hash.
Strip the archive's top-level directory for the library, and that directory
plus `/integrations/otel` for the adapter. The enclosing checkout override
and development toolchain apply only to standalone builds. Register one
Lean toolchain in the consuming root and depend on
`@lean_logger_otel_integration//:otel`.

## Event conversion and delivery

`Loggers.OpenTelemetry.event` sets the instrumentation scope to the logger
name. A captured `LogEvent.correlation?` supplies the native trace ID, span
ID and all eight flag bits. The optional `context` argument provides a
fallback when the event has no correlation. Timestamps outside the unsigned
64-bit nanosecond range use the OTLP unset value of zero.

The body is now the compact `Loggers.Format.json` string. Read `message`,
`context`, `fields` and `cause` from that object. The former `log.context`,
`log.fields` and `exception` attributes are no longer emitted. Physical source
paths are omitted. By default the only attributes are `code.namespace` and
`code.function.name`.

Both `event` and `appender` accept `promoteAttributes : List String := []`.
Only allowlist context keys whose values the application controls, including
bindings supplied through dynamic context APIs. For example, to make two
trusted context values available to a Collector's `groupbyattrs` processor,
configure the appender as follows.

```lean
import Loggers.OpenTelemetry

def sink (destination : OpenTelemetry.Logs.Logger) : Loggers.Runtime.AppenderSpec :=
  Loggers.OpenTelemetry.appender destination (promoteAttributes := ["region", "worker_id"])
```

- Selection uses exact keys, in list order, once per key. When a hand-built
  event repeats a context key, the last binding determines eligibility.
- Strings, booleans, integers and finite floats are copied. Integers outside
  the signed 64-bit range become exact decimal strings in attributes.
- Absent or invalid keys, nulls, nonfinite numbers, objects and arrays are
  skipped. The source keys and `trace_id`, `span_id`, `trace_flags` are reserved.
- The full JSON body is preserved. Fields, causes and nested values cannot
  supply or override a promoted attribute.

`Loggers.OpenTelemetry.appender` borrows an OpenTelemetry logger. The optional
`contextOf` callback runs only for events without captured correlation.
The `flush` callback is also optional.
Delivery isolates errors from `emit`. Explicit flush and close report flush
errors to the caller. Closing the appender performs one final flush and
leaves the provider and channel under the caller's ownership.
