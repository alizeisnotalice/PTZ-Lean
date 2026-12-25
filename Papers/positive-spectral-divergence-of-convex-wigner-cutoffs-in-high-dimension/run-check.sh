#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake exe cache get
lake build
lake env lean audit/PaperStatement.lean
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean audit/Axioms.lean > "$log"
cat "$log"
python3 audit/verify.py "$log"
