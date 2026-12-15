# Optional OpenTelemetry integration

The standalone Bazel target `//:otel` provides `Loggers.OpenTelemetry` for
the enclosing `lean-logger` checkout. It uses Lean 4.35.0 and depends on
the public logger facade and `OpenTelemetry.Context`. The integration
test captures records in memory and requires no collector or network service.

Run the test from the repository root with

```sh
./integrations/otel/test.sh
```

The script checks the module graph and runs the test against the checked-in
lockfile. [MODULE.bazel](MODULE.bazel) pins the public archives for
`rules_lean`, `otel-lean`, `grpc-lean` (including both bundled protobuf
modules), `http2-lean`, and `tls13-lean`. Bazel resolves the transport pins
because only the root module can supply overrides. The adapter itself uses
the transport-independent logs API.

## Event conversion and delivery

`Loggers.OpenTelemetry.event` takes a strict event and an optional immutable
trace context. It exports the logger name as the instrumentation scope,
keeps context and fields in separate attributes, and preserves nested values
and causes. The source module and declaration are included without file paths.

- Integers outside the signed 64-bit range become exact decimal strings.
- Null and nonfinite floating-point values become empty values.
- Empty keys are omitted. The last occurrence of a duplicate key wins.
- Timestamps before the Unix epoch or beyond the unsigned 64-bit nanosecond
  range use the OTLP unset value of zero.

`Loggers.OpenTelemetry.appender` borrows an OpenTelemetry logger and accepts
an event-to-context function and a flush callback. Both are optional.
Delivery isolates errors from `emit`. Explicit flush and close report flush
errors to the caller. Closing the appender performs one final flush and
leaves the provider and channel under the caller's ownership.
