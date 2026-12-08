#!/usr/bin/env bash
set -euo pipefail
integration_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd -- "$integration_dir"
bazel mod graph --lockfile_mode=error >/dev/null
bazel test //... --jobs=4 --lockfile_mode=error --test_output=errors
