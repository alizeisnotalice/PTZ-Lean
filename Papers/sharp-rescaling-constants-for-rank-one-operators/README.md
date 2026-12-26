# Sharp Rescaling Constants for Rank-One Operators (R369)

This independent Lean 4 package formalizes the actual rank-one operators,
optimal squared Bessel balancing costs, and completely bounded norms in
the public manuscript **Sharp Rescaling Constants for Rank-One Operators**,
Hexagon [2612.07580v1](https://hexagonmath.org/2612.07580v1).

The publicly downloadable source was locked before work on the proof. Its
main TeX SHA-256 is
`147c1651a23eb7c63ee57de607d7ca7d00d29380a0e6834db4231c1b6db1a3a0`
(byte-identical to the archived original submission). Public PDF SHA-256
`711fff98321595650a47a9eaa91820b9f27073dd4f51f16c1f85c6ca08b96b11`.
Public source archive SHA-256
`b4fd7dd9abd98eb9693aab24ff16a1337aa3307c184d0abe49d52c38d3c3b95a`.

## Reproduce

Required Lean toolchain: `leanprover/lean4:v4.20.0`. The Lake lockfile
pins Mathlib exactly at `c211948581bde9846a99e32d97a03f0d5307c31e`.
From this package directory:

```sh
sha256sum -c SHA256SUMS
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean R369/Audit.lean
```

On macOS without GNU coreutils, use `shasum -a 256 -c SHA256SUMS`.
The related R245/R248/R356/R493 folders contain exactly the reusable
source dependencies needed by this package. No compiled artifacts,
external theorem assumptions, or files from a working tree are required.
The default target is `R369`; the umbrella is `R369.lean`.
All declarations are in namespace `R369.Actual` except scalar constants
in `R369` and reused verified dependencies.

## Actual paper scope and declaration mapping

* Definitions and displayed (1.1) factorization: `rankOne` is an actual
  continuous linear map over any Mathlib `RCLike` scalar field; inner
  products use Mathlib's linear-in-second convention, so the same operator
  as the manuscript is `rankOne m ψ φ x = (m * inner ψ x) • φ`.
  `rankOne_factorization` proves the conjugated scalar constraint. The
  cost `rescalingCost` is the actual infimum over scalar factor sequences
  with squared Bessel costs, not an arbitrary cost function. For countable
  families the ENNReal versions `seriesC`, `seriesBessel`,
  `seriesCost` retain all finite subsets and zeros. For nonzero Hilbert
  spaces `seriesBessel_eq_original` and `seriesC_eq_original` prove
  exact equality to the manuscript's unit-sphere sums, including divergent
  nonnegative sums. Zero-dimensional spaces use the equivalent harmless
  unit-ball convention. `seriesC_eq_signedC` proves C equals the true
  supremum over all finite unimodular signed continuous linear sums.
  `uncondNorm_le_rescalingCost` and `seriesC_le_cost` prove C ≤ B.
* **Theorem 1.1, finite fixed dimensions.** `actual_finite_upper` proves
  the genuine Euclidean rank-one upper bound with exact first-coordinate
  mean of the actual uniform sphere. `fixed_dimension_finite_upper` and
  `fixed_dimension_countable_upper` transport through genuine linear
  isometries; `actual_real_Hilbert_dimension` and
  `actual_complex_Hilbert_dimension` use actual orthonormal bases of
  arbitrary finite-dimensional Hilbert spaces. `sharp_family` constructs
  finite examples by genuine probability-sphere partitions; the normalized
  identity moments certify the lower bound. `sharpConstant_le` and
  `fixed_dimension_sharp` quantify over all constants satisfying the
  inequality, proving optimality. `sharpConstant_eq_paper` rewrites
  the expression as the paper's exact K_{p,q}. These statements include
  all positive dimensions and all finite families, without an asymptotic
  restriction.
* **Theorem 1.1, arbitrary Hilbert/countable.** `finiteCompression`
  constructs true orthogonal projections onto the finite vector spans
  and orthonormal-basis isometries. The exact uncond and Bessel costs are
  preserved. `positiveBox_selection` and `active_weights` construct
  actual global positive weights from finite admissible constraints
  using compact products; `extend_active_weights` treats zero symbols
  and one-sided zero vectors with exact factorization and a summable
  geometric allowance. `seriesCost_eq_finiteCostSup` proves equality
  of actual infinite infimum and supremum of finite costs.
  `countable_real_upper`, `countable_complex_upper`,
  `theorem_1_1_real`, `theorem_1_1_complex` prove the universal constants
  π/2 and 4/π and finiteness under C<∞. `finite_real_universal_sharp` and
  `finite_complex_universal_sharp` show no smaller constant works
  even on finite square examples. This is not conditional on any
  unproved infinite-family transfer theorem.
* **Lemma 2.1.** `actual_dual` gives the maximum of the actual
  geometric-mean moment expression using a compact regularization
  argument and actual differentiability, not a postulated Sion
  minimax theorem. The original sphere convex hull is addressed exactly
  by `actual_sphere_dual`. `exactSphereHull_compact` and
  `exactDensityHull` identify that hull with the genuine PSD trace-one
  matrix moments; the trace is real for a Hermitian PSD matrix.
  `finite_cost_attained` proves actual balancing infimum attained
  when both vectors at each index are nonzero (in particular for every
  active finite family). This proof uses closed compact finite coordinate
  boxes and all actual unit-ball tests.
* Section 3 radial constants: `gaussExpectedNorm_gamma`,
  `complex_gaussNorm_gamma` give the exact Gamma quotient for the
  normalized real and standard circular complex Gaussian radial
  expectations. `real_gaussNorm_one`, `complex_gaussNorm_one` give
  the exact first absolute moments; `realLaw_mu_formula`,
  `complex_mu_formula_exact` give μ=c/E||G||.
  `real_mu_limit`, `complex_mu_limit` prove the exact asymptotic.
  The formal upper-bound proof uses covariance square roots and uniform
  sphere integration/Jensen as an equivalent proof route, rather than
  invoking a blanket Gaussian-concavity assumption. All covariance,
  real/complex angular projection, probability normalization and
  finite partition statements are actual proved lemmas.
* **Proposition 4.1.** `finiteCB_eq_cost` gives exact cb equality for
  every finite complex family. `ampPair` is the actual matrix-level
  pairing, over every finite Hilbert tuple and every independent
  Euclidean contraction. `align_contraction` constructs the genuine
  rank-one phase-aligning contraction; `ampTerm_pair` identifies this
  pairing with the actual action on the Hilbert direct sum. For countable
  families `seriesCBFinite_eq_cost`, `ampTerm_series_summable`,
  `seriesCBActual_eq_cost`, and `actualAmplifiedNorm_eq_cost` construct
  the actual norm-convergent amplifier at every finite matrix size,
  prove that its supremum of genuine continuous operator norms equals
  the cost, and justify finite zero-extension. The manuscript's original
  unconditional-convergence premise is provided directly by
  `proposition_4_1_countable`.
* Section 5: `unconditional_seriesC_finite` uses two actual
  Banach–Steinhaus applications and absolute scalar convergence.
  `synthesis_summable` and `factored_multiplier_summable` prove
  norm-convergence of the actual vector series for arbitrary bounded
  coefficients (the unit-ball bound, with scaling extending to any
  finite coefficient bound). `actualMultiplier` constructs the
  actual continuous linear map on the original Hilbert spaces, and
  `actualMultiplier_norm_le` proves its norm bound. Finally
  `actual_lower_frames` proves both stated lower-frame inequalities
  for an actual continuously invertible multiplier, with the exact
  inverse operator norm and true squared Bessel analysis sums.

The proof package intentionally uses some alternative equivalent
derivations rather than transcribing every line of the manuscript.
No asserted main result is encoded as a premise. `R369/Audit.lean`
checks the principal actual definitions and theorem endpoints above.
