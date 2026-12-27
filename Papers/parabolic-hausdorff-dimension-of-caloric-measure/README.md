# Parabolic Hausdorff dimension of caloric measure

Lean 4 formalization of [Hexagon 2612.02317v1](https://hexagonmath.org/2612.02317v1), by Yibo Peng, Haotian Tang and Zhihao Zheng.

**Verified (2026-12-27):** 1146/1146 local modules independently rebuilt from zero; 6894 direct standard-only axiom checks (6664 distinct); the official fresh kernel checker on the complete umbrella exited successfully. This covers all three theorems, two propositions, eleven lemmas, the unconditional elliptic-gap corollary, and 10,368 exact Appendix panels.

- [Independent verification record](verification/VERIFICATION.md)
- [Exact original statement crosswalk](source/verification/LITERAL-PAPER-SCOPE-FULL-PUBLIC-V1.md)
- [Complete public v1 manuscript](source/paper/v1.pdf)
- [Lean entry point](source/CaloricActualPublicV1Umbrella.lean)

The source subdirectory preserves the author's immutable mathematical source and historical audit documentation. The independent result above supersedes the historical pending status in the freeze. See the independent verification record for precisely which nonmathematical diagnostic paths were redacted.

## Reproduce

Use Lean 4.36.0 and the exact pinned upstream library caches in `source/lake-manifest.json`. No project olean files are distributed. Place the toolchain's bin directory on PATH.

```sh
cd source
python3 replay.py --root "$PWD" --plan --checker-module CaloricActualPublicV1Umbrella
python3 replay.py --root "$PWD" --lean /absolute/Lean-4.36.0/bin/lean --packages /absolute/exact-pinned-external-packages --out /absolute/new-output --checker-module CaloricActualPublicV1Umbrella
```

The output directory must be newly absent. Source replay and fresh kernel check are separate acceptance gates. The successful independent run did not reuse local project objects from an earlier build.
