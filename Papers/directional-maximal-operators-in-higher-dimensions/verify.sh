#!/bin/sh
set -eu
cd "$(dirname "$0")"
if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake env lean Directional/AuditFullPaper.lean
