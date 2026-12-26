# Reusable proof mechanisms from the public directional characterization

These modules contain actual mathematical proofs, not proof templates
supplied with an assumed target. Each can be extracted with its transitive
imports. They are for Lean 4.20.0 / Mathlib c211948581bde9846a99e32d97a03f0d5307c31e.

1. **Literal geometric gaps, arbitrary decay and rank.** Entry points:
   `literal_division_strip_cover`, `divisionRank_gap`,
   `annOrder_division_strip`, `literalGap_annOrder`, `gapCover_literal`,
   `scalar_annOrder_of_weight`, `scalarWeight_literalCover_equiv`.
   The actual division sequence is allowed signs, repeated terms, and a
   retained limit/retained division points. Choose N with λ^N<1/2;
   each one-sided closed annular strip has at most N division points.
   The finite lower-rank partition uses cardinality of division points
   strictly below x, then separately handles retained division points.
   Applicable to finite-union lacunary and scalar hierarchy proofs.
   Limits: λ∈(0,1); conversion to literal bounded cover uses boundedness.

2. **Chart-invariant actual orthogonalization.** Entry points:
   `actual_form_orth_decomposition`, `actual_chart_vectors`,
   `actual_pivot_exists`, `pivot_upper`, `gramExpansion_actual`,
   `gramCancellation_pair`, `orth_pivot_region`,
   `actual_complexity_orthogonal`.
   Minimize finite lexicographic pivot score over all permutations;
   use true Gram–Schmidt residuals and exact triangular expansion.
   Significant cancellation forces two comparable nonzero summands;
   these fall into a bounded range of old dyadic ratio slices. Retain
   remainder for one true orthonormal basis in the actual subspace.
   Applicable to finite-dimensional coordinate-invariant dyadic slice
   decompositions. Limits: original basis linearly independent on its
   true span, zero sets separately handled; no assertion of uniform
   numerical condition number.

3. **Planar lift and stable area via actual physical geometry.**
   Entry points: `actual_rank_two_chart`, `actual_planar_lift`,
   `actual_planar_area_continuous`, `actual_planar_lift_approx`,
   `compact_thickening_volume`, `actual_compact_segment_transport`.
   Use actual right inverse plus kernel isomorphism. Slab thickening
   compensation is controlled by true kernel velocities; product-box
   volume ratio tends to 1. Cramer coordinates give eventual membership
   away from the four null affine lines of each strip; dominated
   convergence proves finite union area continuous. The lift turns
   actual finite segment relations into real circular tube witnesses.
   Limits: rank two, finite list of transverse strips, positive volumes,
   strict margin in the segment transfer; does not prove arbitrary
   unbounded or nontransverse geometric continuity.

4. **Exact all-Lp Fourier square release from dense Schwartz input.**
   Entry points: `actual_schwartz_dense_Lp`, `ratioVector_power`,
   `ratioVector_memLp`, `ratioVector_norm_bound`,
   `actual_ratio_square_Lp`, `actual_ratio_square_allLp_uniform`,
   `actual_ratio_coordinate_compat`, `actual_literal_ratio_square_allLp`.
   Actual continuous compact approximation in Lp, smooth uniform
   approximation and a compact cutoff give genuine Schwartz density.
   Bundle finite multipliers into an actual Euclidean ℓ²-valued vector;
   prove real Lp norm from exact ENNReal energy and finite estimates.
   Transfer the linear map to the actual dense Schwartz image submodule,
   extend by Banach completeness, propagate norm bound by closedness.
   Finite index sets agree on overlapping coordinates by dense-domain
   equality and continuity. Useful for general vector-valued multiplier
   proofs. Limits: p finite, p≥1 for Banach machinery; this multiplier
   uniform estimate has p>1. Not an extrapolation to endpoint p=1.

These are additional to the actual Borsuk–Ulam simplicial-chain construction,
the exact survival/equidistribution and physical tube realization, and the
actual all-p smooth ratio multiplier/localization proof in the main package.
