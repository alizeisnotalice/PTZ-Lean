#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake exe cache get
lake build R493
lake env lean AuditR493MainComplete.lean
lake env lean AuditR493UpperReceiver.lean
lake env lean AuditR493Sharp.lean
lake env lean AuditR493Numbered.lean
