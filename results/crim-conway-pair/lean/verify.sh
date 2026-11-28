#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN:=lean}"
export LEAN_PATH=".${LEAN_PATH:+:${LEAN_PATH}}"
"$LEAN" --version
for m in CrimSix Generic HookTables Hooks; do
  "$LEAN" -DwarningAsError=true -o "$m.olean" "$m.lean"
done
