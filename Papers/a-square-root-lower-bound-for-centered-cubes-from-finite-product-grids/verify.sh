#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -n "${PTZ_PACKAGES_ROOT:-}" ]]; then
  packages="$PTZ_PACKAGES_ROOT"
else
  lake exe cache get
  packages="$PWD/.lake/packages"
fi
lean_bin="${LEAN_BIN:-$(elan which lean)}"
work="$(mktemp -d)"
python3 Tools/replay_checked.py --packages "$packages" --lean "$lean_bin" --out "$work/output"
printf 'Replay evidence: %s\n' "$work/output/REPLAY-RESULT.json"
