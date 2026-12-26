# Exact public manuscript coverage — Hexagon 2612.07154v2

Public source lock (on original Mac mini): `source-lock/public-v2.tex`, SHA256
`2c71325fb33124a1af217950e0c6f0282cbc4b85462189563db10f87ed2ea245`.
This package uses Lean 4.20.0 and Mathlib commit
`c211948581bde9846a99e32d97a03f0d5307c31e`. The original manuscript is not changed.
Labels below are from the parent's exact TeX-source check, not inferred from headlines.

## Main theorems (separate environment counter)

| Paper statement | Lean entry points | Semantic coverage |
|---|---|---|
| Theorem A | `Directional.actual_theorem_A`, `actual_theorem_A_explicit`, `actual_fixed_section_counterexample` | Explicit unit vectors in every D≥3; countable with one accumulation point; all compact scalar observations have uniform order 2, actual arbitrarily thin tube witnesses, no weak bounds. The construction's stronger monotone geometric witnesses imply literal arbitrary-sign complete gaps through the proved conversion. |
| Theorem B | `Directional.actual_theorem_B`, `actual_finiteRank_tolerance_iff`, `actual_single_weak_allStrong` | Unit-sphere direction sets, actual adaptive rank, true finite-subfamily restricted weak (p≥1), all strong (p>1), absence of genuine Kakeya tube-type witnesses. All four predicates equivalent. |
| Theorem C | `Directional.actual_geometric_realization_precise`, `actual_geometric_realization` | Genuine Euclidean direction geometry, finite branch construction, true volume and dyadic/precision parameter gain, actual circular tubes. |
| Theorem D | `Directional.actual_theorem_D`, `actual_theorem_D_sphere`, `actual_theorem_D_sum` | Actual Lp bounds for line and circular-tube maximal operators for every p>1 and fixed adaptive rank, with dimension/tolerance/rank constants. Handles arbitrary nonzero representatives by normalized axes; does not assume coordinate conditioning or countability of arbitrary speeds. |

## Numbered auxiliary statements

| Source label | Actual Lean declaration(s) | Scope |
|---|---|---|
| def:rank | `HasTree`, `treeWeight`, `adaptiveWeight`, `HasFiniteRank`; `actual_tree_iff`, `finiteRank_iff_bounded_depth` | Binary tree depth is encoded with weight depth+1 for nonempty witnesses, 0 on empty. Thus a maximal depth ≤q is the bound weight≤q+1. Projective forms and denominators are actual real linear maps. |
| def:gaps | `LiteralGapClass`, `LiteralGapCover`, `divisionSet`, `gapComponent` | Arbitrary λ∈(0,1), arbitrary signs, true limit and retained division points, each full convex component of the complement, depth zero subsingleton. |
| lem:chart | `actual_chart_ratio`, `actual_section_coordinate`, `actual_form_orth_decomposition`, `sectionObservation_bounded` | Positive cone rescaled into actual unit-distance affine sections; genuine real Riesz normal/tangent directions; compact sections give bounded real observations. |
| lem:ann | `annOrder_complete_gap`, `gapCover_literal`, `literalGap_annOrder`, `literalGapCover_annOrder`, `annOrder_monoSet`, `annOrder_union`, `annOrder_finiteUnion`, `annOrder_fractional` | Annular⇄literal complete gap; reverse covers arbitrary geometric decay, sign changes, repeated/retained division points, not merely ordered successive sequence gaps. Bounded-image fractional transport, subsets and unions. |
| prop:scale | `Directional.Example.amplitude_step`, `amplitude_sep`, `delta_sep`, `delta_ratio_bound`, `delta_iter_bound`, `tail_bound`, `z_lower`, `z_upper`, `first_difference_scale` | Exact dyadic/block/amplitude/δ recursions and separation/scale inequalities. |
| cor:kp | `actual_fixed_section_counterexample` | Earlier proposed equivalence fails: fixed literal section test with no uniform weak bounds for either maximal operator. |
| lem:oneway | `actual_annOrder_scalar_bound` | Actual scalar rank from uniform annular order, correct root-child depth. |
| lem:union | `actual_weight_union`, `scalarWeight_union` | Actual finite binary tree union weight inequality. |
| lem:precision, rem:precision | `actual_partition_retain`, `preciseDepth`, `precise_depth_refinement`, `precisionB_bound`, `actual_precision`, `actual_precision_geometric` | Finite integer depth recursion; actual numerator and band re-centering; original depth, fixed tolerance and geometric target precision. |
| lem:odd | `Directional.Borsuk.actual_oddSphereZero`, `actual_simultaneous_selection` | Simultaneous choice for every witness and old denominator; genuine odd-sphere zero proof (F₂ chain complexes, equivariant subdivision, Euclidean mesh). No Borsuk–Ulam postulate. |
| cor:drop | `actual_rank_reduction`, `scalarWeight_annular_drop` | One new form, simultaneous annular coverage and rank drop or dimension drop; actual finite covers. |
| def:cost, prop:cost, rem sec:costrec | `Complexity`, `actual_finite_complexity`, `actual_complexity_of_oddZero` with actual odd-sphere zero, finite cost recursion | Actual coordinate hyperplanes and ratio slices, actual containing-subspace maps, finite uniform complexity cost. |
| lem:survive | `actual_survival_vertex`, `actual_survival_rec`, `indexed_survival_probability` | Genuine independent random phases, union probability (not count of paths), exact survival recursion. |
| rem Counting paths and measuring union | `actual_survival_bounds`, `actual_edgeOverlap_exact`, `actual_late_mass`, `actual_early_mass`, `actual_survival_mass_gain` | Actual event mass, not multiplicity expectation; exact gain. |
| lem:equi | `actual_phaseFourier_average`, `actual_phaseFourier_tendsto`, `actual_phase_equidistribution`, `actual_accessible_equidistribution` | Actual torus Haar and weak probability convergence; full finite phase-vector tests. |
| lem:thick | `actual_finite_thickening`, `actual_thickening_transport`, `actual_haar_image_scaling`, `actual_compact_segment_transport` | True physical Euclidean tube neighborhoods, genuine Haar scaling, preserved segment containment and volume. |
| cor:bad | `actual_infinite_rank_dyadic`, `actual_infinite_rank_Kakeya`, `actual_infinite_rank_no_weak`, `actual_infinite_rank_hasKakeya` | Actual rank-infinite implication, not an assumed Kakeya property; all p≥1 restricted-weak failure. |
| lem:square | `actual_ratio_square`, `actual_ratio_square_allLp_uniform`, `actual_literal_ratio_square_allLp`, `actual_ratio_square_source`, `ratioVector_power`, `actual_schwartz_dense_Lp` | Genuine finite ratio Fourier multipliers, arbitrary finite J, no imported product multiplier assumption. Joint output lives in actual Lebesgue Lp(ℓ²(J)); actual bounded extension from dense Schwartz agrees with true Fourier multipliers there; overlaps of finite index sets have identical scalar operators by dense-domain continuity, exact square integral identity, numerical p>1 supplies the Banach instance, and dimension/p coefficient uniform in Γ,J. No smoothness restriction on final Lp data. |
| lem:upper | `actual_complexity_upper`, `actual_dyadic_localization` | Actual uniform strong finite-line bound for finite complexity and every p>1, plus full countable direction sets; analytic estimate itself proved without assumed localization. |
| prop:orth | `actual_complexity_orthogonal`, `actual_orthogonal_step`, `actual_pivot_exists`, `gramExpansion_actual`, `gramCancellation_pair`, `orth_pivot_region` | Actual orthonormal basis in containing subspace; no arbitrary linear-image constructor in orthogonal complexity. Exact finite permutation pivot, Gram–Schmidt expansion/cancellation and dyadic comparisons. |
| lem:cyl | `actual_line_to_tube`, `actual_strong_tube_of_line` | Actual circular cylinders, actual centered Euclidean-ball maximal data and line max. Finite/countable axes and actual a.e. measurability. |
| prop:scalar | `scalar_annOrder_of_weight`, `scalarWeight_literalCover_equiv`, `actual_annOrder_scalar_bound` | Uniform finite scalar depth ⇔ literal uniform complete-gap cover for bounded real families; if r≤q (weight≤q+1), actual annular order≤q. |
| th:shadow | `actual_section_cover_iff_fixed`, `actual_section_characterization_two`, `actual_fixedWeight_eq_adaptive_two` | Uniform cover of every actual relatively compact section and tangent observation, all normals/basepoints, iff fixed finite rank. In 2D true fixed/adaptive equality. |
| cor:sep | `actual_strict_fixed_adaptive_separation` | Every fixed tolerance in (0,1/2), all D≥3, exact strict finite/infinite separation. |
| cor:forward | `actual_forward_implications`, `actual_forward_equivalence_two`, `actual_fixed_section_counterexample` | Actual implication strong bounds→fixed section test, strong bounds⇔no Kakeya type, failure of test→Kakeya. Reversed implication false in D≥3; all equivalent in D=2. |
| unlabelled Consequences proposition | `actual_rank_closure`, `actual_closure_boundedness` | For each smaller η and larger η′ actual rank inequalities on the topological closure, and closure invariance of all boundedness/Kakeya predicates on unit sphere. |
| Appendix prop:lift | `actual_planar_lift`, `actual_rank_two_chart`, `actual_planar_lift_chart` | Actual finite transverse planar parallelogram strips, true rank-two map and kernel coordinates; real circular tubes with admissibility and exact dilation gain. |
| Appendix following unnamed lemma | `actual_planar_area_continuous`, `actual_planar_lift_approx`, `planarStrip_eventual_mem` | Actual fixed finite strip unions; a.e. membership from null boundary lines and dominated convergence; approximation of projected physical displacements and same lift gain. |

The exact main source package was verified on Mac mini, then Linux Lean imported the identical
pinned compiled project modules successfully. Newly integrated auxiliary sources were verified on
the isolated private Dot cloud Linux workspace, with one serial Lean compiler, sharing only the
official pinned Mathlib cache. The final source archive subsequently passed the independent clean source replay on 2026-12-26 (353 modules, 217 direct axiom checks). See verification/ for the factual replay evidence; no internal research archive is included. This file is a mathematical declaration
crosswalk, not a publication or a claim of third-party external review.
