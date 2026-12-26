#!/usr/bin/env python3
"""Independent source-only project replay against exact official Lean and
pinned read-only upstream dependency sources/artifacts. No existing project
compiled output is consulted. --plan is static and NEVER executes Lean.
For actual replay obtain a safe compiler allocation first.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_LEAN = "4.36.0"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^\s*#print\s+axioms\s+([\w.\u0080-\uffff']+)", re.M)
AXIOM = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
NOAXIOM = re.compile(r"^'([^']+)' does not depend on any axioms\.?$")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe)\b")

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def strip_comments(s):
    # Lean nested block comments; strings stay in place (fail closed).
    out = []
    i = depth = 0
    while i < len(s):
        tok = s[i:i+2]
        if depth:
            if tok == "/-": depth += 1; i += 2
            elif tok == "-/": depth -= 1; i += 2
            else:
                out.append("\n" if s[i] == "\n" else " ")
                i += 1
        elif tok == "/-": depth = 1; i += 2; out.append(" ")
        elif tok == "--":
            j = s.find("\n", i)
            i = len(s) if j == -1 else j
        else: out.append(s[i]); i += 1
    if depth: raise RuntimeError("Unclosed source comment")
    return "".join(out)

def load():
    by_module = {}
    for p in sorted(ROOT.rglob("*.lean")):
        if any(part.startswith(".") for part in p.relative_to(ROOT).parts): continue
        s = strip_comments(p.read_text())
        if FORBIDDEN.search(s):
            raise RuntimeError(f"Forbidden source construct in {p}: {FORBIDDEN.search(s).group()}")
        name = ".".join(p.relative_to(ROOT).with_suffix("").parts)
        imports = [m for ln in s.splitlines() if ln.startswith("import ")
                   for m in ln.split()[1:]]
        by_module[name] = (p, imports, DECL.findall(s))
    target = "GridSqrt"
    visiting, done, result = set(), set(), []
    def dfs(m):
        if m in done: return
        if m in visiting: raise RuntimeError("Cyclic import at " + m)
        visiting.add(m)
        for dep in by_module[m][1]:
            if dep in by_module: dfs(dep)
        visiting.remove(m); done.add(m); result.append(m)
    dfs(target)
    for m in by_module: dfs(m)
    roots = sorted({i for p, imports, names in by_module.values() for i in imports if i not in by_module})
    # Missing local modules must never fall through to an old project cache.
    unknown_local = [m for m in roots if m == target or m.startswith(target + ".")]
    if unknown_local:
        raise RuntimeError(f"Missing local source imports: {unknown_local}")
    return by_module, result, roots

def dep_libs(packages):
    lock = json.loads((ROOT/"lake-manifest.json").read_text())
    libs = []
    for p in lock["packages"]:
        d = packages/p["name"]
        rev = subprocess.check_output(["git","-C",str(d),"rev-parse","HEAD"], text=True).strip()
        if rev != p["rev"]: raise RuntimeError(f"Pin mismatch: {p['name']}: {rev} != {p['rev']}")
        if subprocess.check_output(["git","-C",str(d),"status","--porcelain","--untracked-files=no"],text=True).strip():
            raise RuntimeError(f"Tracked dependency source modified: {p['name']}")
        lib = d/".lake/build/lib/lean"
        if lib.is_dir(): libs.append(str(lib.resolve()))
        elif p["name"] != "Cli": raise RuntimeError(f"Missing pinned upstream cache: {p['name']}")
        print("PIN",p["name"],rev,flush=True)
    return libs

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--plan", action="store_true")
    ap.add_argument("--packages", type=Path)
    ap.add_argument("--lean", type=Path)
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    by_module, plan, roots = load()
    names = sorted({n for m in plan for n in by_module[m][2]})
    print("LOCAL", len(plan), "EXTERNAL ROOTS", len(roots), "AUDIT TARGETS", len(names))
    if a.plan:
        print("\n".join(f"{m}\t{sha(by_module[m][0])}" for m in plan))
        print("EXTERNAL",*roots,sep="\n")
        return
    if not (a.packages and a.lean and a.out):
        ap.error("Actual replay requires --packages, --lean, and a NEW --out")
    out = a.out.resolve()
    if out.exists(): raise RuntimeError("Output directory must not exist")
    if ROOT in out.parents or out == ROOT:
        raise RuntimeError("Use a new output directory outside source project")
    if a.lean.resolve().name != "lean": raise RuntimeError("Pass actual Lean executable")
    env = os.environ.copy()
    for key in ("LEAN_PATH","LEAN_SYSROOT","LEAN_SRC_PATH","LEAN4_SYSROOT","LEAN_NUM_THREADS"):
        env.pop(key,None)
    ver = subprocess.check_output([str(a.lean.resolve()),"--version"],env=env,text=True).strip()
    if f"version {EXPECTED_LEAN}," not in ver: raise RuntimeError(f"Wrong Lean version: {ver}")
    libs = dep_libs(a.packages.resolve())
    print("LEAN",ver,flush=True)
    out.mkdir(); build = out/"lib"; build.mkdir(); logs = out/"logs"; logs.mkdir()
    env["LEAN_PATH"] = os.pathsep.join([str(build)]+libs)
    env["LEAN_NUM_THREADS"]="1"
    seen = {}
    for i,m in enumerate(plan,1):
        source,_,audit_names = by_module[m]
        if source.resolve() != source.absolute():
            raise RuntimeError(f"Symlinked local source: {source}")
        dest = build/Path(*m.split(".")).with_suffix(".olean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        cmd = [str(a.lean.resolve()),"-j1",f"--root={ROOT}","-o",str(dest),str(source)]
        p = subprocess.run(cmd,cwd=out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log = logs/(m+".log"); log.write_text(p.stdout)
        if p.returncode != 0 or not dest.is_file():
            raise RuntimeError(f"FAIL {m}, {log}")
        if re.search(r"declaration uses 'sorry'|depends on axioms:.*sorryAx",p.stdout):
            raise RuntimeError(f"Forbidden admitted proof: {m}")
        observed = []
        for line in p.stdout.splitlines():
            z = AXIOM.match(line)
            if z:
                axioms = {x.strip() for x in z.group(2).split(",") if x.strip()}
                if not axioms <= STANDARD: raise RuntimeError(f"Added axiom {z.group(1)}: {axioms}")
                n = z.group(1)
                observed.append(n); seen[n]=sorted(axioms)
                continue
            z = NOAXIOM.match(line)
            if z:
                n=z.group(1);observed.append(n);seen[n]=[]
        if observed != audit_names:
            raise RuntimeError(f"Unexpected, missing, or reordered audit output for {m}: {observed} vs {audit_names}")
        print(f"PASS {i}/{len(plan)} {m} sha256={sha(source)}",flush=True)
    if set(seen) != set(names): raise RuntimeError("Incomplete axiom audit")
    (out/"REPLAY-RESULT.json").write_text(json.dumps({
        "status":"PASS", "toolchain":ver,"modules":plan,
        "source_hashes":{m:sha(by_module[m][0]) for m in plan},
        "direct_axioms":seen,"pins":json.loads((ROOT/"lake-manifest.json").read_text())
    },indent=2)+"\n")
    print(f"PASS source-only: {len(plan)} local modules; {len(seen)} audited declarations",flush=True)
if __name__=="__main__": main()
