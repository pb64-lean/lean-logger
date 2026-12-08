# Optional OpenTelemetry integration

This Bazel module provides `Loggers.OpenTelemetry` as an optional adapter for
structured logging. It builds the enclosing `lean-logger` checkout with Lean
4.35.0. Its `MODULE.bazel` pins public archives for `rules_lean`, `otel-lean`,
`grpc-lean` v0.2.0, `http2-lean`, and `tls13-lean`. To run the integration
test against the checked-in lockfile from any directory, use

```sh
bash path/to/lean-logger/integrations/otel/test.sh
```

`event` converts strict events and takes explicit immutable tracing context.
`appender` plugs into the existing runtime and accepts an event-to-context
function plus an optional flush callback. It borrows the OTel logger and never
closes the provider/channel. Nested structured values and causes are retained;
out-of-int64 integers become exact decimal strings, nonfinite floats become
empty values, duplicate object keys use the last value, and source paths are
omitted. Failure-isolated delivery cannot change application results.
