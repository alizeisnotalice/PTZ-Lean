#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build R427
lake env lean AuditR427Full.lean > replay-axioms.log
python3 - <<'PY'
from pathlib import Path
import re
s=Path("replay-axioms.log").read_text()
assert not re.search(r"(^|\n).*error:",s), "Lean error"
lines=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
assert len(lines)==32, (len(lines),"Expected 32 exact transitive axiom audits")
allowed={"propext","Classical.choice","Quot.sound"}
for line in lines:
    assert set(x.strip() for x in line.split(",") if x.strip())<=allowed,line
print("PASS: 32 transitive Lean axiom audits, only standard axioms")
PY
