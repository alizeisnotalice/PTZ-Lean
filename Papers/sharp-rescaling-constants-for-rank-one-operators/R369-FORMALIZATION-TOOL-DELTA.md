# Formalization tool delta R369

The following reusable, genuine Lean modules were proved in the package
for Sharp Rescaling Constants for Rank-One Operators (R369).

1. **Convex regularization for min–max geometric means.** Actual compact
   convex moment hulls, regularized geometric mean maximization,
   derivatives along convex segments, and finite ε→0 transfer.
   `ActualHulls`, `ActualRegularDual`, `ActualMaximizer`, `ActualDual`.
   Avoid relying on a general minimax black box when the optimal
   reciprocal weights can be recovered from a regularized maximizer.
2. **Real/complex uniform-sphere Gaussian bridge.** Actual real-product
   Gaussian marginals, homogeneous polar expectation, true realification
   isometry into complex Euclidean space, first/second projection laws,
   covariance square roots, Gamma quotient limit, and compact probability
   quadrature. `ActualGaussProjection`, `ActualGaussRadial`,
   `ActualSphereLaw`, `ActualComplexSphere`, `ActualCovariance`,
   `ActualSphereModel`, `ActualQuadrature`, `ActualGaussianExact`.
   Reuse for normalized moment and random-frame extremizers.
3. **Exact moment density representation.** Arbitrary finite convex
   moments reduced to fixed-size columns via true PSD square root;
   original sphere hull exact trace-one PSD image and compactness,
   positive normalization. `ActualSphereHull`, `ActualDensity`.
4. **Finite-to-countable infimum compactness.** Arbitrary positive
   bounded intervals, closed directed tests in compact products, with
   actual active scalar factors; avoid divisions by zero and extend
   inactive terms by summable explicit geometric allowances.
   `ActualCompactWeights`, `ActualActiveSelection`, `ActualInactive`,
   `ActualSeries`, `ActualAttainment`. Handles finite-family exact
   minimizers and countable infima without claiming unattainable
   one-sided-zero minimizers.
5. **True operator norm/CB and actual series.** Unimodular phase alignment,
   double uniform boundedness, Cauchy net synthesis, Hilbert direct sums
   and finite-rank contraction alignment; actual amplified norm limit,
   finite zero extension and exact cb identification.
   `ActualOperatorC`, `ActualSynthesis`, `ActualMultiplier`,
   `ActualAmplification`, `ActualCB`, `ActualAmpTerm`,
   `ActualFullCB`, `ActualAmpOperator`, `ActualFrame`.

Portability: source-only package with pinned Lean v4.20.0 and Mathlib
c211948581bde9846a99e32d97a03f0d5307c31e; no native Codex inference,
generated certificates or new assumptions. Tool integration into the
main PTZ formalization-tools index should occur only after the root
independent semantic and clean-build review. The scope is rank-one
balancing, Hilbert-space Bessel moment and matrix amplification, not
a claim of a universal general-operator theorem.
