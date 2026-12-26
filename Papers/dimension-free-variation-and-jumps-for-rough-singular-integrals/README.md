# R324 — Dimension-Free Variation and Jumps for Rough Singular Integrals

Full actual Theorem 2.1 of [public v2](https://hexagonmath.org/2612.07289v2), including (1), (2), principal value and dimension-independent constants. See [statement map](STATEMENT-MAP.md), [independent audit](ROOT-STATEMENT-AUDIT.md), and [proof scope](PROOF-STATUS.md).

- `R324.R324_Theorem2_1_all_p`: every d≥2, real 1<p<∞, q>2, true mean-zero angular LlogL with surface probability, finite actual Lp moment, all real positive radii, strong maximum, disjoint q-variation and strict jump inequalities, actual principal limit and strong Lp.
- `R324.R324_Theorem2_1_eq2_all_p`: exact summed norm bound, including supremum over λ>0 of the Lp jump norm.
- `R324.R324_Theorem2_1_tail_all_p`: actual outer tail on a single full-measure set for all inner radii.
- `R324.R324_Theorem2_1_MemLp_eq2`, `R324.R324_Theorem2_1_MemLp_representative`: exact Mathlib MemLp/eLpNorm interface and a.e.-measurable representative.

All newly supplied statements have only standard Lean axioms. The 7092-job independent clean project-local build and 62 direct audits are included, plus independent adapter build and 5 direct audits. Earlier conditional legacy files remain in Git history at the previous commit, not in the present build. The public paper is not redistributed here.

## Reproduce

```sh
sh verify.sh
```

Pinned Lean and Mathlib 4.20; the script fetches Mathlib's official dependency cache then compiles the project-local sources. For a fresh replay, use a new checkout without a local `.lake/build`. No precompiled project artifacts included. This is kernel verification, not human peer review.
