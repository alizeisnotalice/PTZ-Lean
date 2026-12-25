#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .lake/build/lib/lean
while IFS= read -r f; do
    o=".lake/build/lib/lean/${f%.lean}.olean"
    mkdir -p "$(dirname "$o")"
    lake env lean -o "$o" "$f"
done < MODULES.txt
lake env lean AuditR263.lean
