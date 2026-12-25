#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake exe cache get
lake build R466
lake env lean AuditR466.lean
