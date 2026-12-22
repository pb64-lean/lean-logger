# Changelog

All notable changes to this project will be documented in this file. The
project has not made a stable release; `0.1.0` is a development coordinate.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added

- Initial Bazel module, layered Lean library targets, Lake editor model, and
  continuous-integration configuration.
- Typed, row-indexed diagnostic context with fresh scoped bindings, explicit
  rebinding, canonical lookup and erasure, dynamic merge policies, redaction,
  and immutable task snapshots.
- Separate typed event-local fields, strict events, causes, provenance, and
  level-gated lazy logging forms.
- Stable compact-text and JSON encoders plus schema-aware compiled patterns
  with elaboration-time literal validation.
- Hierarchical logger levels, ordered filters, serialized console, byte, and
  file appenders, diagnostic isolation, startup unwind, and bracketed runtime
  lifecycle management.
- Bounded asynchronous appenders with three overflow policies, flush barriers,
  coherent statistics, exact worker ownership, supervised failure, compositional
  quiescence, and owner-only terminal batches.
- Bounded deterministic-LRU duplicate suppression with stable structured keys
  and suppression start, resumption, eviction, and close records.
- Deterministic clocks, captures, and promise-based concurrency gates for
  application tests.
- Dependency-mode integration coverage for the public Bazel module surface.
- An optional OpenTelemetry appender with explicit trace correlation and a
  standalone Bazel integration test in CI.
- Validated trace and span correlation with scoped capture, immutable task
  propagation and optional lowercase hex fields in JSON.
- Byte-bounded UTF-8 payload parts with structured metadata and proofs of
  reassembly and size bounds.

### Changed

- Upgraded the supported Lean compiler to 4.35.0. Bazel builds now use the
  shared Nix toolchain from `rules_lean`.
- UTC date patterns support the Lean 4.35 day-period fields (`b` and `B`)
  and generic time-zone name (`v`). Week-based fields retain their ISO
  calendar boundaries.
- Refreshed the OpenTelemetry, gRPC, HTTP/2 and TLS archive pins in the
  optional integration.
- The OpenTelemetry adapter sends the full event as JSON in the body and
  promotes only selected scalar context bindings. Captured correlation sets
  the native trace fields ahead of any fallback context. Downstream builds
  select their own Lean toolchain.

### Fixed

- Typed lookups reject paths that might skip a shadowing binding.
- Logging macros defer monadic payloads until the level and error checks pass.
- Async delivery retains diagnostic suppression across worker boundaries.
  Deferred hook delivery no longer silences earlier independent observers.
  Large `dropOldest` queues preserve flush fences using constant stack space.
- Discarded hook, logging, and cleanup errors preserve the reporting decision
  for a primary failure, even when both errors are identical.
- JSON numbers round-trip finite binary64 values, including negative zero.
- Duplicate suppression recognizes repeated NaNs at every nesting depth.
- Literal pattern schemas always use case-sensitive string membership.
- OpenTelemetry timestamps outside the OTLP range now use zero. Nested
  attribute conversion skips overwritten values and preserves the order of
  the surviving keys.
- `mdc?` only converts the requested contextual binding.
- Invalid async and duplicate-suppression settings fail before acquiring
  sinks, including files opened in truncate mode.
- Owner-supplied terminal events bypass ordinary filters during sequential
  shutdown as well as atomic shutdown.
