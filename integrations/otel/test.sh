#!/usr/bin/env bash
set -euo pipefail
integration_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd -- "$integration_dir"
bazel mod graph --lockfile_mode=error >/dev/null
bazel test //... --lockfile_mode=error --nocache_test_results --jobs=6 --test_output=errors
