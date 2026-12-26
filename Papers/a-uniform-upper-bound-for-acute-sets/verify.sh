#!/bin/sh
set -eu
cd "$(dirname "$0")"
ROOT=$(pwd -P)
if [ -z "${PTZ_PACKAGES_ROOT:-}" ]; then
  printf '%s\n' 'Set PTZ_PACKAGES_ROOT to the directory containing all nine exact pinned dependency checkouts and their Lean cache.' >&2
  printf '%s\n' 'Prepare it outside this paper directory using the committed lake-manifest.json and Lean 4.20.0 (lake exe cache get).' >&2
  exit 2
fi
: "${LEAN_BIN:=lean}"
: "${OUTPUT_DIR:=$(dirname "$ROOT")/acute-sets-fresh-output}"
exec python3 "$ROOT/Tools/replay.py" --packages-root "$PTZ_PACKAGES_ROOT" --lean "$LEAN_BIN" --out "$OUTPUT_DIR" "$@"
