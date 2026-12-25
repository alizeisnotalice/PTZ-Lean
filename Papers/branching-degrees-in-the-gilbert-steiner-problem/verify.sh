#!/bin/sh
# Run from any directory. All project imports and transitive package pins are
# kept in the source tree and manifest, respectively.
set -eu
cd "$(dirname "$0")"
lake build
lake env lean ScopeAuditStandalone.lean
lake env lean Audit.lean
lake env lean AuditCross.lean
lake env lean SphereAudit.lean
printf '%s\n' 'Project build and reference-statement checks passed.'
