# A uniform upper bound for acute sets

**Yibo Peng · Haotian Tang · Zhihao Zheng**

School of Mathematical Sciences (Peng, Tang); School of Physics and Astronomy (Zheng), Beijing Normal University, Beijing, China.

Exact public manuscript: [Hexagon 2612.05506v1](https://hexagonmath.org/2612.05506v1). [Statement crosswalk and original manuscript hashes](SCOPE.md).

## Verification status

**Independent clean source-only replay: PASS, 2026-12-26.** All 157 local proof and audit modules were recompiled from a new, initially empty local build directory using Lean 4.20.0 and the exact nine pinned upstream dependencies. Every one of the 59 distinct named direct axiom guards passed, with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` (or no axioms for some arithmetic declarations). Source hashes were checked before and after. The local proof author's earlier separately frozen source also passed. The package contains no compiled local proof objects.

- [Independent replay log](verification/COLD-SOURCE-REPLAY.log), [direct axiom log](verification/ROOT-PAPER-AXIOMS.log), [exact verification result](verification/ROOT-RESULT.json), and [source manifest](SOURCE-SHA256SUMS).

The exact paper has nine numbered results. All nine are covered: Theorem 1.1, Lemmas 2.1/2.2/2.3, Proposition 3.1, Lemmas 4.1/4.2, and Propositions 5.1/6.1. The source-to-paper mapping in SCOPE.md states each actual mathematical hypothesis, all constants and the analytic/numerical bridge. The main theorem in `AcuteSets/PaperMain.lean` proves that for every integer d≥2, every ordinary Euclidean acute set is finite and its cardinality is strictly less than (1999/2000)·2^d. No convention that assigns zero cardinality to an infinite set is used. The proof covers empty and lower-dimensional affine spans as well.

The actual continuous Gaussian gain and density penalty estimates are linked to the exact original 999-rectangle rational certificate, 81-entry comparison grid, Mills continued-fraction and Horner calculations. No floating-point oracle, target-equivalent assumption, or placeholder is used. Earlier external background theorems cited in the paper are not a claim of separate novelty or independently re-proving every historical result. The package is a machine-checked formalization of the explicitly mapped claims, not human peer review or Palomar registration.

## Reproduce

Lean 4.20.0, Mathlib commit c211948581bde9846a99e32d97a03f0d5307c31e and all eight transitive upstream dependencies are locked in the supplied Lake manifest. The exact previously verified R193 dependency source is included. Prepare the exact nine external dependency checkouts and their Lean cache outside this package. Run from the paper directory:

```sh
PTZ_PACKAGES_ROOT=/path/to/pinned/packages LEAN_BIN=/path/to/lean ./verify.sh
```

Or run the exact Python replay (the method used independently):

```sh
python3 Tools/replay.py --packages-root /path/to/pinned/packages \
  --lean /path/to/lean-4.20.0/bin/lean --out /path/to/new-output
```

The fresh output must not previously exist; choose `OUTPUT_DIR` for the wrapper if needed. The replay checks dependency commits and tracked-source cleanliness, every local source identity, import closure, every actual kernel exit and all direct axiom names. No prior local project objects are imported or included. The replay checks 4 GiB available RAM and 5 GiB free disk before every serial module. The wrapper is a convenience calling the same source-verified replay. The independent execution uses the Python replay above. Logs replace the local workspace prefix with a neutral label; the raw log hashes are included. The complete original source freeze's manifest and archive hashes are recorded in ROOT-RESULT.json.

[Transferable proof techniques](TOOL.md) and [full file manifest](SHA256SUMS).
