#!/usr/bin/env python3
"""Verify and replay all local Lean sources serially in a fresh directory.

No project-generated object file is read from an existing project. The only
cached objects accepted are the pinned upstream libraries. A check-only run
uses Python and Git metadata (if --packages is supplied), not Lean.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.20.0"
SOURCE_MANIFEST_SHA256 = "4acc13973eba3d96724cfeaa4fcdbbfaec9a5f56fa01390a9afaff4fd4160ccc"
SOURCE_COUNT = 237
GUARD_COUNT = 716
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PINS = {
    "mathlib": "c211948581bde9846a99e32d97a03f0d5307c31e",
    "plausible": "2ac43674e92a695e96caac19f4002b25434636da",
    "LeanSearchClient": "6c62474116f525d2814f0157bb468bf3a4f9f120",
    "importGraph": "a11bcb5238149ae5d8a0aa5e2f8eddf8a3a9b27d",
    "proofwidgets": "21e6a0522cd2ae6cf88e9da99a1dd010408ab306",
    "aesop": "ddfca7829bf8aa4083cdf9633935dddbb28b7b2a",
    "Qq": "2865ea099ab1dd8d6fc93381d77a4ac87a85527a",
    "batteries": "7a0d63fbf8fd350e891868a06d9927efa545ac1e",
    "Cli": "f9e25dcbed001489c53bceeb1f1d50bbaf7451d4",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_manifest(filename):
    entries = {}
    for line in (ROOT / filename).read_text(encoding="utf-8").splitlines():
        digest, name = line.split(None, 1)
        rel = PurePosixPath(name)
        require(not rel.is_absolute() and ".." not in rel.parts and str(rel) == name,
                f"Unsafe manifest path: {name}")
        require(name not in entries and re.fullmatch(r"[0-9a-f]{64}", digest),
                f"Invalid or duplicate manifest entry: {name}")
        path = ROOT / name
        require(path.is_file() and not path.is_symlink() and path.resolve() == ROOT / name,
                f"Missing or symlinked file: {name}")
        require(sha256(path) == digest, f"SHA256 mismatch: {name}")
        entries[name] = digest
    return entries


def code_only(text):
    """Exclude strings, line comments and nested block comments."""
    i, depth, out = 0, 0, []
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j == -1 else j
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, "Unterminated block comment in source")
    return "".join(out)


def build_order(sources):
    modules = {r[:-5].replace("/", "."): r for r in sources}
    local_prefixes = {n.split(".")[0] for n in modules}
    imports, guards = {}, {}
    for name, rel in modules.items():
        source = (ROOT / rel).read_text(encoding="utf-8")
        code = code_only(source)
        require(not re.search(r"(?<![\w.])(?:sorry|admit|sorryAx)(?![\w.])", code)
                and not re.search(r"^\s*(?:private\s+)?axiom\s+", code, re.M),
                f"Explicit proof gap in {rel}")
        imports[name] = []
        for match in re.finditer(r"^import\s+([^\n]+)", code, re.M):
            for dep in match.group(1).split():
                require(dep in modules or dep.split(".")[0] not in local_prefixes,
                        f"Missing local source {dep} imported by {name}")
                if dep in modules:
                    imports[name].append(dep)
        guards[name] = re.findall(r"^#print axioms\s+([^\s]+)", code, re.M)
    visited, pending, order = set(), set(), []

    def visit(name):
        if name in visited:
            return
        require(name not in pending, f"Import cycle at {name}")
        pending.add(name)
        for dep in imports[name]:
            visit(dep)
        pending.remove(name)
        visited.add(name)
        order.append(name)

    visit("AuditFullPlanar")
    require(visited == set(modules), "AuditFullPlanar import closure is not the exact source manifest")
    require(len(order) == SOURCE_COUNT, "Unexpected local module count")
    require(sum(map(len, guards.values())) == GUARD_COUNT, "Unexpected source audit guard count")
    return modules, local_prefixes, order, guards


def check_packages(packages, local_prefixes):
    libraries = []
    for name, revision in PINS.items():
        repo = packages / name
        head = subprocess.check_output(
            ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
        require(head == revision, f"Wrong upstream revision: {name}: {head}")
        clean = subprocess.check_output(
            ["git", "-C", str(repo), "status", "--porcelain", "--untracked-files=no"],
            text=True)
        require(not clean.strip(), f"Modified tracked upstream files: {name}")
        lib = (repo / ".lake" / "build" / "lib" / "lean").resolve()
        require(lib.is_dir(), f"Missing compiled upstream library: {name}")
        for prefix in local_prefixes:
            require(not (lib / prefix).exists()
                    and not (lib / (prefix + ".olean")).exists(),
                    f"Unexpected locally named project object in upstream library: {name}/{prefix}")
        libraries.append(lib)
    return libraries


def check_output(name, output, expected):
    require(not re.search(r"(?im)^.*(?:error:|declaration uses 'sorry'|sorryAx)", output),
            f"Kernel error or proof-gap diagnostic in {name}")
    observed = []
    for m in re.finditer(
            r"^'(.+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            output, re.M):
        axioms = {s.strip() for s in (m.group(2) or "").split(",") if s.strip()}
        require(axioms <= STANDARD_AXIOMS, f"{name}: {m.group(1)} has nonstandard axioms {axioms}")
        observed.append(m.group(1))
    require(observed == expected,
            f"Missing, extra, or out-of-order axiom guards in {name}: expected {expected}, got {observed}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check-only", action="store_true", help="Verify sources and configuration without Lean")
    p.add_argument("--packages", type=Path, help="Pinned upstream-only .lake/packages directory")
    p.add_argument("--run-dir", type=Path, help="New directory (must not already exist)")
    args = p.parse_args()
    require(sha256(ROOT / "SOURCE-SHA256SUMS") == SOURCE_MANIFEST_SHA256,
            "Unexpected source manifest identity")
    sources = read_manifest("SOURCE-SHA256SUMS")
    config = read_manifest("CONFIG-PAPER-SHA256SUMS")
    require(set(config) == {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "2612.02412v1.pdf"},
            "Unexpected configuration/paper manifest entries")
    require((ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN,
            "Unexpected toolchain pin")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    require({x["name"]: x["rev"] for x in manifest["packages"]} == PINS
            and len(manifest["packages"]) == len(PINS), "Unexpected upstream pins")
    modules, prefixes, order, guards = build_order(sources)
    print(f"Source/statement audit plan: {len(order)} modules; {GUARD_COUNT} embedded guards; all source and configuration hashes verified.",
          flush=True)
    libraries = check_packages(args.packages.resolve(), prefixes) if args.packages else []
    if args.check_only:
        print("CHECK-ONLY PASS (no Lean compilation performed).")
        return
    require(args.packages is not None and args.run_dir is not None,
            "Replay requires --packages and --run-dir.")
    run = args.run_dir.resolve()
    require(not run.exists(), f"Replay directory already exists: {run}")
    run.mkdir(parents=True)
    source_root = run / "source"
    build_root = run / "objects"
    log_root = run / "logs"
    for directory in (source_root, build_root, log_root):
        directory.mkdir()
    for rel, digest in {**sources, **config}.items():
        dest = source_root / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, dest)
        require(sha256(dest) == digest, f"Fresh source copy mismatch: {rel}")
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["LEAN_PATH"] = os.pathsep.join(str(x) for x in [build_root, *libraries])
    lean = ["elan", "run", TOOLCHAIN, "lean"]
    version = subprocess.check_output(lean + ["--version"], env=env, cwd=source_root, text=True)
    require(re.search(r"(?<![\d.])4\.20\.0(?![\d.\w-])", version),
            f"Wrong compiler version: {version}")
    (run / "lean-version.txt").write_text(version)
    compiled, audited = 0, 0
    for name in order:
        src = source_root / modules[name]
        obj = build_root / (name.replace(".", "/") + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = log_root / (name + ".log")
        require(not obj.exists(), f"Unexpected pre-existing project object: {name}")
        command = lean + ["-j1", "--root=" + str(source_root), "-o", str(obj), str(src)]
        print(f"[{compiled + 1}/{len(order)}] {name}", flush=True)
        with log.open("w", encoding="utf-8") as stream:
            result = subprocess.run(command, env=env, cwd=source_root,
                                    stdout=stream, stderr=subprocess.STDOUT)
        require(result.returncode == 0 and obj.is_file(), f"Lean failed: {name}; see {log}")
        check_output(name, log.read_text(encoding="utf-8"), guards[name])
        compiled += 1
        audited += len(guards[name])
    require(compiled == SOURCE_COUNT and audited == GUARD_COUNT,
            "Unexpected final module/guard count")
    summary = {"toolchain": TOOLCHAIN, "source_manifest_sha256": SOURCE_MANIFEST_SHA256,
               "compiled_modules": compiled, "direct_guard_occurrences": audited,
               "final_direct_guards": len(guards["AuditFullPlanar"]),
               "allowed_axioms": sorted(STANDARD_AXIOMS),
               "status": "PASS (fresh local source and project object directory)"}
    (run / "REPLAY-RESULT.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError, subprocess.CalledProcessError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)
