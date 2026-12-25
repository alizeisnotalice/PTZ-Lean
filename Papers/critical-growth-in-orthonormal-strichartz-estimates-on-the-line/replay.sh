#!/bin/sh
set -eu
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
lake build
lake env lean Audit.lean
