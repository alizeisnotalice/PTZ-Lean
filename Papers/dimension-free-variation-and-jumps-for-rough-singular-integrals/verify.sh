#!/bin/sh
set -eu
cd "$(dirname "$0")"
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
lake exe cache get
LEAN_NUM_THREADS=1 lake build R324
lake env lean R324/FullAllPSourceAudit.lean
LEAN_NUM_THREADS=1 lake build R324.ActualMemLpSourceAdapter
lake env lean RootMemLpAudit.lean
