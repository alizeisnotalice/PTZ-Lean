# Universal projection directions of upper box dimension zero

Lean formalization of [Hexagon 2612.07287v2](https://hexagonmath.org/2612.07287v2), by Yibo Peng, Haotian Tang and Zhihao Zheng. Both original numbered statements are formalized with their mathematical objects and quantifiers:

- Theorem 1.1: `R339.CSWZ.actual_grassmann_full_law`, actual nonatomic Grassmann probability supported on a compact set of upper box dimension zero, with the stated source-specific almost-everywhere projection dimension conclusions for analytic sets and finite nonzero Borel measures.
- Lemma 3.1: `R339.Actual.manuscript_lemma_3_1`, the actual endpoint digit law, all ordinary dyadic depths and exact printed constants; additionally `literal_finite_branching` for arbitrary measurable subsets.

## Verification

Independent source-only replay completed December 26, 2026 with 341 local proof modules, an umbrella and audit/statement scripts; 120 distinct direct axiom checks passed, each axiom-free or restricted to `propext`, `Classical.choice`, and `Quot.sound`. No project-generated object files were reused. The original paper was not changed. This is an actual Lean kernel verification of the formalized statements, not peer review or Palomar acceptance.

- Lean 4.20.0 (77cfc4d1a4f6) and exact Mathlib commit `c211948581bde9846a99e32d97a03f0d5307c31e`. Full dependency pin map in `verification/PINS.json`.
- [Exact statement crosswalk](NUMBERED-STATEMENT-CROSSWALK.md), [independent verification result](verification/ROOT-RESULT.json), [main log](verification/main-replay.log), [literal auxiliary proof log](verification/lemma31-delta-replay.log).

## Reproduce

Install the pinned Lean toolchain and prepare the exact Mathlib checkout, including its standard dependency cache:

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout c211948581bde9846a99e32d97a03f0d5307c31e
(cd mathlib4 && lake exe cache get)
```

In this paper directory, use `MATHLIB_ROOT=/absolute/path/to/mathlib4 ./verify.sh`. The script validates source hashes, version and nine Git pins, refuses preexisting project outputs, runs the entire source DAG serially, then both audits and statement checks. By default it writes to `fresh-output`, set `OUTPUT_DIR` to choose a new directory. The independent proof replay used the same exact sources and dependency pins. `--plan` checks the source and dependency environment without compiling.
