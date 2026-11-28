#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
lean_bin=${LEAN:-lean}
if [[ $lean_bin == */* && $lean_bin != /* ]]; then lean_bin="$PWD/$lean_bin"; fi
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
(cd ../../crim-even-rank/lean && "$lean_bin" -DwarningAsError=true -o "$work/BoundaryGame.olean" BoundaryGame.lean)
LEAN_PATH="$work" "$lean_bin" -DwarningAsError=true Stack.lean
