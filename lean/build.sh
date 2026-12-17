#!/usr/bin/env bash
set -euo pipefail

# Reproducible zero-Lake stock Lean 4.33.1 build and leanchecker replay.
# Pinned revisions:
#   lean4:              v4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6)
#   mathlib4:           v4.33.1 (commit 0df444a360eaa60ab8c11dca51a86af692955474)
#   batteries:          commit 4488d40d070b9700d4d5a6aa342f0d40c31b2a2d
#   formal-conjectures: commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53
#
# Usage:
#   ./build.sh --sources-only
#   LEAN_BIN=/path/to/lean FORMAL_CONJECTURES_DIR=/path/to/formal-conjectures ./build.sh [--jobs 2]

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
exec python3 -B "$HERE/verify_l5.py" "$@"
