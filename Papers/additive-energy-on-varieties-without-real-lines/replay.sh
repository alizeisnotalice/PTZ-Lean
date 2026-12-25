#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build R163
lake env lean AuditR163V10Full.lean
