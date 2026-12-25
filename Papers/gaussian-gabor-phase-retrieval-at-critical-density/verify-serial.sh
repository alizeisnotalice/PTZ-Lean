#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]; then
  lake exe cache get
fi
mkdir -p .lake/build/lib/lean/R366
while IFS= read -r mod; do
  path=${mod//./\/}
  printf 'Building %s\n' "$mod"
  lake env lean -o ".lake/build/lib/lean/$path.olean" "$path.lean"
done < MODULES.txt
lake env lean AuditR366Full.lean
