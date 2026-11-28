#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
lean_bin=${LEAN:-lean}
"$lean_bin" --version
"$lean_bin" -DwarningAsError=true -o "$build/BoundaryGame.olean" BoundaryGame.lean
LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}" "$lean_bin" -DwarningAsError=true MeldThickHooks.lean
