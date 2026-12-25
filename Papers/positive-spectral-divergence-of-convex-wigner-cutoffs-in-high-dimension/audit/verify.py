"""Verify paper theorem axiom lists and exclude admissions, declarations and code escapes."""
from pathlib import Path
import re
import sys
root = Path(__file__).resolve().parent.parent
declarations = re.findall(r'^#print axioms (\S+)$', (root/'audit/Axioms.lean').read_text(), re.M)
log = Path(sys.argv[1]).read_text()
seen = {}
for decl, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
    parsed = {x.strip() for x in axioms.split(',') if x.strip()}
    if not parsed <= {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit(f'Unexpected axiom in {decl}: {parsed}')
    seen[decl] = parsed
if set(declarations) != set(seen):
    raise SystemExit(f'Missing/extra axiom outputs: {set(declarations)^set(seen)}')
sources = sorted((root/'R506').glob('*.lean')) + [root/'R506.lean']
for p in sources:
    if re.search(r'\b(sorry|admit|axiom|unsafe|opaque|native_decide|implemented_by|run_tac|extern|elab)\b', p.read_text()):
        raise SystemExit(f'Forbidden source construct in {p.name}')
print(f'PASS: {len(sources)} project Lean sources; {len(seen)} audited declarations; allowed foundational axioms only.')
