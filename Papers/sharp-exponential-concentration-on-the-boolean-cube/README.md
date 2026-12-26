# R274 — Sharp Exponential Concentration on the Boolean Cube
Complete actual formalization of the mathematical results in public Hexagon 2612.07288v2. Exact source lock in source-lock/SOURCE-LOCK.md. No numerical or conditional receiver substituted for the finite global estimate.

## Public statement correspondence
| Public claim | Exact actual declaration(s) |
|---|---|
| Introduction, (1) | R274.actual_equation_1, R274.actualN_eq_N: the optimal true complex-valued Boolean-cube sup norm over the actual uniform probability L1, all natural n and d≤n (including n=0 and d=0), exactly D(n,floor(d/2)) ≤ N(n,d) ≤ (n+2)^17 D(n,ceil(d/2)). |
| Uniform exponential order and (PS) signed/complex counting estimate | actual_entropy_log_bound gives absolute logarithmic error at most 20 log(n+2), uniformly for all n≥1, d≤n. actual_PS_limit proves every sequence d_n/n→δ∈[0,1]. actual_uniform_counting_bound and actual_PS_fixed_delta give the explicit original counting estimate for every complex Walsh polynomial (and therefore signed), including all d≤δn. |
| (2) root minimizer | actual_equation_2, exists_minimizer_with_d_roots, augment_minimizer_step. Genuine real polynomial degree, normalization, exact objective minimum, d increasing distinct positive integer roots, and exact ordered normalized product. |
| (3) outside-root ratio | actual_equation_3, outside_root_bound, outside_root_sq_bound. Denominator nonzero is proved; literal quotient n^4 bound. |
| (4) extra binomial weight | actual_equation_4, W_eq_ratio_mul_w. Actual binomial weights, literal ratio and two inequalities for k≤n. |
| (5) interior factor | actual_equation_5, interior_P1_ratio_bound. Literal quantitative quotient with nonzero denominator. |
| (6) strict log convexity | actual_equation_6, interior_weighted_strict_log_convex, root_block_transport. Exact factor k(k+1)/((k−1)(k+2)) times h(h+1)/((h−1)(h+2)), greater than 1, and exact lower ratio of weighted squares. Full alternating-root transport. |
| (7) ordinary endpoint | endpoint_dist_le_two_bound, every_even_root_bounded_by_nonroot. Receiver includes arbitrary root blocks, not just interior. |
| (8) terminal matched-pair product | actual_equation_8, prod_one_add_div_eq_choose, prod_odd_sq_le_choose, terminal_inside_prod_le, terminal_block_bound. Full terminal run, exact actual product/choose factor, and sharper (n+2)^3 endpoint bound. |
| (9) central square comparison | weighted_sq_le_L1, root_poly_L1_lower_bound. Exact (n+2)^17 uniform weighted estimate without assumed root-transport hypothesis. |
| Sharpness and entropy | lower_bound_witness, walsh_cauchy_schwarz, exp_binEntropy_div_le_D, D_le_mul_exp_binEntropy, log_D_floor_lower, log_D_ceil_upper, binEntropy_eq_negMulLog. |

## Actual object fidelity
HasDegreeLe is the true finite Walsh expansion with all coefficients above the degree cutoff zero. This is proved equivalent to the restriction of arbitrary complex multivariate polynomials of total degree at most d by degree_iff_polynomial_restriction; polynomial_restriction_degree and the explicit product walshPolynomial prove both directions. actualN_eq_mvPolynomialSup identifies the actual optimal constant over genuine nonzero restrictions, not just symbolic degree labels. The actual unit-cube probability is 2^(−n) times counting measure, proven probability; cubeL1 is a genuine Bochner integral, equal to the normalized finite sum, and the numerator is the true finite Pi sup norm with attained maximum. actualN_eq_N bridges the point-ratio supremum in the original proof to the exact manuscript optimal norm ratio. These are independent new actual statements, not postulated assumptions.

The original proof of the complete signed upper bound is via actual compact minimization after symmetrization, actual root augmentation, alternating-root bounds including strict convexity and the terminal block. Sharp lower uses actual finite kernel and Parseval. No new statements assumed. No priority claim.

## Reproduction

Pinned Lean v4.20.0 and mathlib c211948581bde9846a99e32d97a03f0d5307c31e with exact transitive dependency revisions in lake-manifest.json.

    lake exe cache get
    lake build R274
    lake env lean audits/R274PublicV2Check.lean
    shasum -a 256 -c SHA256SUMS

All eleven source modules and umbrella built; independently expanded actual norm and polynomial target, plus explicit direct axiom audit. Root clean replay remains separate.
