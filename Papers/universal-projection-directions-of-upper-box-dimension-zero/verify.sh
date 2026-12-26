#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${MATHLIB_ROOT:?Set MATHLIB_ROOT to the exact pinned Mathlib4 checkout with cache}"
exec python3 verify_source.py --mathlib-root "$MATHLIB_ROOT" --lean "${LEAN_BIN:-lean}" --out "${OUTPUT_DIR:-fresh-output}" "$@"
