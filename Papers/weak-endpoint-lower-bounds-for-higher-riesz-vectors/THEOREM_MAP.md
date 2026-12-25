# Exact map to Hexagon 2612.07585v1

The theorem names below are Lean declarations. Unless stated otherwise their
namespace is `R356.Actual`. All refer to actual Euclidean spaces, the induced
probability sphere measure, and Lebesgue integration defined in the included
source. The original theorem hypotheses are not introduced as fields of a
proof-certificate structure.

| Manuscript claim | Exact Lean declaration | Scope and derivation |
|---|---|---|
| §1 actual homogeneous harmonic polynomial class | harmonic_class_exact | Smooth functions with genuine degree-k homogeneity and ordinary coordinate Laplacian zero are equivalent to genuine polynomial harmonicity; the homogeneous polynomial representation is verified by iterated derivatives. |
| §2 orthonormal basis, normalized addition identity | harmImage_nontrivial, harmY_harmonic, harmY_inner, harmY_addition | Actual restriction image in real L² of sphere, finite dimension/card strictly positive, arbitrary orthonormal basis, normalization 1/n and pointwise sum of squares 1. |
| §1 cancellation / physical PV exists on smooth tests | harmonic_mean_value, physicalScalarPV_tendsto, higherPV_tendsto | Actual mean value, sphere integral cancellation, integrable physical subtraction and vector limit on every normalized real C∞ compact test. |
| §2 Fourier symbol and physical/L² compatibility | harmonic_gaussian_fourier, timeKernel_fourier_tendsto, timeKernel_conv_tendsto_PV, physicalPV_eq_actualL2 | True angular-polynomial Gaussian Fourier formula, exact classical time kernels, actual Fourier convergence, complex L² Plancherel multiplier and equality to geometric PV for smooth integrable bounded L² input. |
| **Theorem 1.1** L² norm identity, three weak constants and ordering | paper_theorem_1_1, paper_l2_isometry, paper_theorem_1_1_weak, actual_weak_ordering | Actual complex L² norm squared sum and real C∞_c unit L¹ test supremum with Lebesgue outer measure; actual pointwise V≤M≤Msep on this class. The proof works for every positive degree and d≥2 (hence the printed k≤d range), arbitrary actual normalized basis. |
| Theorem 1.1 fixed-degree asymptotic | R356.weakLowerBound_asymptotic, weakLowerBound_eventually_comparable, weak_vector_diverges | Exact explicit formula ratio tends to one, true Gamma midpoint log-convexity squeeze and recurrence; divergence for k≥3. |
| **Lemma 2.1** exact kernel weak quasi-norm and operator lower | higherKernel_level_measure, paper_lemma_2_1_weak | Every positive level, arbitrary finite actual harmonic family. Exact polar measure; nonnegative genuine smooth bump, actual convolution tending to kernel, monotone measure limit. All three physical weak test constants dominate exact same D times integral F. |
| §3 actual distinct coordinates and union bound | actualDistinct_harmonic, distinct_vector_bounds | Actual product polynomials indexed by all embeddings Fin k ↪ Fin d, genuine Laplacian zero and angular norm squared bounds with exact binomial(k,2) factor. |
| §3 exact fourth moment and weak/L² estimates | sphereFourth_rotation, sphereFourth_exact, sphereFourth_sum, actual_distinct_l2_contraction, actual_distinct_angular_lower, actual_distinct_weak_lower, distinct_factor_tendsto | True sphere rotations/reflections, 3/(d(d+2)) and total 3/(d+2). Actual complex L² contraction and weak lower for V/M/sep, with claimed leading factor tending to one. |
| §3 ordered/unordered comparison | ordered_fiber_card, actual_ordered_l2_repeat, actual_ordered_pv_repeat, actual_ordered_M_repeat, actual_ordered_sep_repeat, actual_ordered_weak_scaling | Exactly k! embeddings for each k-element subset, actual L² output energy factor k!, actual weak test pointwise factors sqrt(k!) and exact three weak-norm scaling equations. Norm-ratio invariance is the scalar cancellation already in R356.ordered_unordered_ratio_invariant. |
| **Proposition 4.1** upper | scalar_class_l1_upper, paper_proposition_4_1 | Every genuine normalized scalar harmonic; actual tangent spectral energy and gradient estimate. Rather than the printed degree-k Fourier coefficient bound, use a finite polynomial Lagrange derivative bound depending only on k. |
| **Proposition 4.1** lower | gaussCoeff_unit_projection, randomL1_expectation, randomL2_expectation, gaussian_projection_abs_tail, goodGaussian_lower, sphere_exists_net, scalar_class_l1_lower, paper_proposition_4_1 | Actual Gaussian finite Euclidean measure, standard normal law on every sphere direction, Fubini, finite packing net, and choice of actual normalized polynomial. Alternate elementary good-event bound m²/16 suffices instead of m²/4; no probabilistic event or sphere covering supplied as assumption. Positive constants depend only on fixed k, all d≥max(2,k). |
| §4 largest scalar point-mass kernel order | scalar_kernel_pointmass_order | Actual lower witness and all-polynomial upper, with true normalized class and power (k−3)/2, as d tends to infinity. |
| **Proposition 5.1** actual strong lower | ballConv_norm_lower, fixedDim_strong_energy, paper_proposition_5_1 | Every k≥1, p in entire stated range, actual positive constant independent of p and genuine admissible dimension and any normalized basis there, unit-ball input. For each physical operator its true integral p-energy root is ≥ c_k(p−1)^(−k/2) times the ball volume to 1/p. True harmonic zonal angle positivity, actual inverse-distance ball mean by Poisson mass, radial integration. Independent scalar arithmetic proof selects d≥3. |

Notes on real and complex conventions: the weak tests use real scalar
functions, consistent with a real harmonic basis and the real test-function
lower bounds. These lower witnesses are also complex test functions if the
operator is defined on complex scalars. The L² Fourier extension in the
formalization is genuinely complex and its physical scalar PV compatibility
is established for smooth bounded integrable complex input. The strong lower
certificate only needs the off-support ordinary integral, so any Lp realization
agreeing with that integral has the same lower obstruction; it does not assert
a global strong upper bound. The upper estimate in Proposition 4.1 concerns
only the angular norm / weak kernel point-mass constant, not the operator norm.
