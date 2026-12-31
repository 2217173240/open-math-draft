#!/bin/sh
# Independently check the projection coordinates and the operator criterion.
set -eu
cd "$(dirname "$0")/.."
root=$(pwd -P)
project=${LEAN_PROJECT:-"$root"}
workspace=$(mktemp -d)
trap 'rm -f "$workspace"/Solution_Full.olean* "$workspace"/main.txt "$workspace"/bridge.txt; rmdir "$workspace"' EXIT
cd "$project"
lake env lean -R "$root" -o "$workspace/Solution_Full.olean" "$root/Solution_Full.lean" > "$workspace/main.txt" 2>&1 || {
    cat "$workspace/main.txt" >&2
    exit 1
}
diff -u "$root/verification/lean.log" "$workspace/main.txt"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH" && exec lean "$2"' \
    referee "$workspace" "$root/audit_support/Bridge.lean" > "$workspace/bridge.txt" 2>&1 || {
    cat "$workspace/bridge.txt" >&2
    exit 1
}
diff -u "$root/audit_support/bridge.txt" "$workspace/bridge.txt"
cat "$workspace/bridge.txt"
