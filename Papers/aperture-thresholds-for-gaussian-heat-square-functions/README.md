# Aperture Thresholds for Gaussian Heat Square Functions (R245)

Lean 4 formalization of the public manuscript *Aperture Thresholds for Gaussian Heat Square Functions*, Version 3, corresponding to Hexagon 2612.07293v2. This source-only project contains the proof of the **actual** Theorem 2.1, not a finite scalar surrogate. No paper theorem is a hypothesis of the main result.

## Verification

Lean is pinned to v4.20.0 and mathlib commit `c211948581bde9846a99e32d97a03f0d5307c31e` in `lake-manifest.json`. From the extracted directory with elan installed:

```sh
lake exe cache get
lake build R245
lake env lean AxiomAudit.lean
```

The first command uses the official mathlib cache; it can be omitted if all dependencies will be built locally. No local paths, local olean files, or undeclared mathlib dependencies are required. For an entirely independent rebuild, extract a new copy, leaving its local `.lake/build` absent. The source and audit log checksums are in `SHA256SUMS`.

## Original objects and statement coverage

| Manuscript statement | Lean declaration(s) and scope |
| --- | --- |
| (1), Euclidean heat square function | `HeatSpace d = Fin d → ℝ` with Lebesgue volume; `heatKernel`, `heatKernel_exp`, `heatKernel_mass` are the product Gaussian, its actual density, and probability normalization. `heatP` is complex Bochner heat convolution (P0 identity); `heatGrad` is the actual differentiated kernel and `heatP_actual_coord_deriv` proves the coordinate derivative on integrable input. `actualQ`, `actualSquare` use true positive heat convolution and Lebesgue integral over all t>0; `heatGradSq` sums squared magnitudes of all d coordinate derivatives. `complexInputEnergy` and `squareOutputEnergy` are pth-power norms. `heatAdmissible` quantifies all actual MemLp complex functions; `actualOpNorm` is the infimum of admissible constants in ENNReal. |
| Theorem 2.1, (2) | `theorem_2_1_actual` and `theorem_2_1_dimension_free_iff`: all real 1<p<2 and λ≥0, a finite norm bound for all positive integer d exists iff λ<(p−1)/(2−p). |
| Explicit subcritical constant | `actual_subcritical`, `theorem_2_1_subcritical_actual`: every actual MemLp input, arbitrary d (even d=0), all λ≥0, 1<p<2, and every real p0 with 1+λ/(1+λ)<p0<p. The literal manuscript constant is `subcriticalConstant`; inequality written in pth-power norm form and converted without loss. |
| (3), Gaussian hypercontractivity | `heatR_hypercontractive` via actual nested heat differentiation, positive regularization and genuine Gaussian scaling and dominated convergence; `heatComparison_bounded` gives the literal complex pointwise inequality for every bounded continuous integrable input (including Schwartz), all t>0, x, λ≥0 and p0>1 satisfying λ/(1+λ)≤p0−1. `heatComparison_compact` is the compact-density specialization. |
| Sharp dimension-independent heat maximal bound | `actualHeatMax_energy`, `heatPos_le_actualHeatMax`: every measurable nonnegative input of finite r-energy, r>1, all d and all real positive heat times, actual sharp Doob/Rota factor r/(r−1) in rth-power norm form. |
| (4) | `heatF_subcaloric_identity`, `heatF_grad_bound` plus actual time/coordinate derivative declarations in `ActualFCore` and `ActualSubcaloricComplete`; all t>0, λ≥0, x for measurable L¹ data. |
| (5) | `theorem_eq5_identity`, `heatU_subcaloric` are actual chain-rule identity and lower inequality with eta exactly p[(p−1)−λ(2−p)] for 1<p<2, ε>0, λ≥0; true differentiated regularized U, not hypothesized PDE. |
| (6) | `theorem_eq6_actual`: literal actual extended nonnegative integral, all subcritical parameters and bounded continuous integrable inputs (hence Schwartz); `heatWeightedEn` uses extended multiplication with 0·∞=0, exactly paper's zero convention F=Q=0, F=0<Q mapped to ∞. Proven by regularized energy integration, limits and global monotone union. |
| (7) | `theorem_eq7_actual` and `actualQ_gauss_exact`: exact actual Gaussian formula (positive t, λ≥0); heat P and gradient formula `heatP_gauss`, `heatGradSq_gauss`. |
| Critical aperture | `actual_critical_lower`: each real 1<p<2 admits c>0; for all integer d≥64 the norm is at least c d^(1/4), with actual Gaussian input, true product Gaussian shell measure. |
| Supercritical aperture | `actual_supercritical_lower`: each 1<p<2 and λ>λ* admits c,c'>0 and integer D such that for every d≥D the actual norm is at least c exp(c' d), with the same actual Gaussian. |
| p≥2 | `theorem_2_1_pge2_actual`: every real p≥2 has a finite bound simultaneous in all λ≥0 and all positive integer dimensions. `actual_pgt2` proves p/2 via genuine finite stationary heat Snell + Duhamel and sharp maximal bound; `actual_p2_norm` gives equality 1/√2 for every λ≥0 and d≥1. |

Approximation is justified by `heatLp_extend_compact` (actual compact continuous density in Lp, true kernel Hölder convergence and successive Fatou inequalities), `heatLp_extend` (actual L¹ ∩ Lp truncation), and almost-everywhere invariance. The derivative and kernel identities are proved for actual Euclidean functions and integrals. The alternate heat-interpolation derivation of (3) verifies the same original Gaussian inequality; no external hypercontractivity result is assumed.

## Proof architecture

- `ActualHeatGaussian`, `ActualLowerComplete`: exact probability-normalized Euclidean density, Gaussian integral identities and both lower bounds.
- `ActualP2Complete`: actual norm equality using exact energy, kernel integration and approximation.
- `ActualCore`, `ActualHeatPDE`, `ActualBoundedCore`, `ActualFCore`: actual derivative, heat semigroup and bounded heat calculus.
- `ActualHeatMaxComplete`, `ActualRotaTail`, `ActualRotaMomentCore`, `ActualRotaSharp`: sharp actual maximal inequality.
- `ActualVarianceCore`, `ActualVariancePositiveCore`, `ActualSquareDualCore`, `ActualPgt2Complete`: actual variance/positive duality estimates, true Duhamel identity, complete p>2.
- `ActualSubcaloricComplete`, `ActualSubcriticalEnergy`, `ActualPositiveCore`: true local energy identities and subcritical extraction.
- `ActualHeatRootCore`, `ActualHeatScale`, `ActualNestedSign`, `ActualNestedEndpoint`, `ActualComparison`: actual heat interpolation, endpoint limits, and exact comparison.
- `ActualCompactExtension`, `ActualMainComplete`, `ActualPaperAudit`: unconditional all-Lp bound, theorem conjunction, statement audit.

## Axiom audit

All headline and exact equation declarations in `AxiomAudit.lean` and `ActualPaperAudit.lean` have only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, custom axioms, or proof placeholders. The original manuscript is not edited or included in this proof bundle.
