# PTZ candidate: displaced Gaussian moment → true line-return far-age density ratios

Source-only proof freeze `frozen-Caloric-actual-L6-far-age-20261227` SHA256SUMS `23a29c9afaaa0a46b6746084b0aa5b50ce762871e06d6958ee4dd2f0f3f504e1`. Exact Lean4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. 29 direct standard-only author checks for the four new substantive modules. Root independent replay still pending.

## Reusable method
For a centered true release Gaussian G_h on the line, h>0, and d≥0, the positive-half first moment lost by a displacement is exactly

    ∫₀∞ z(G_h(z)−G_h(z+d)) dz = ∫₀∞ min(z,d)G_h(z) dz ≤ d/2.

Prove by shift substitution and the positive-half mass exactly 1/2. This avoids a first-order approximation or unproved smoothness estimate. For the actual ray first-return density p_z(r), use p_z(r)≤z/(2√π r^(3/2)) at r>0. Therefore the displacement loss in true release flux is ≤d/(4√π r^(3/2)), uniformly h. Integrating h∈(0,1) keeps the same bound. If r≥25, adjacent release response J(r)≥r^(-3/2)/(6π); the true displaced response ≥(1−3b)J(r) at the source width b=2^-18. The actual pocket density bound is ≤6b² J(r). These live in the genuine positive release-label recurrence, not finite guessed transition probabilities.

`actual_displaced_gaussian_moment_identity`, `actual_displaced_gaussian_moment_bound`, `actual_exterior_displacement_pointwise`, `actual_displacedExteriorJ_deficit`, `exteriorJ_far_lower`, `actual_displacedExteriorJ_far_lower` (ActualDisplacedFirstMoment, ActualFarExterior); `actual_each_far_release_bounds`, `actual_far_release_ratio`, `actual_far_nominal_tail`, `actual_far_output_ratio`, `actual_far_second_label_small` (ActualPairFarOutput); `actual_closed_output_late_cap`, `actual_comparison_short_scalar`, `actual_comparison_late_cap`, `actual_comparison_medium_upper/lower` (ActualPairAgeFinish). The literal physical labels, realized closure ages and positive whole-past weights satisfy y0≤1+3y1/2, y1≤1/16 for closed r≥25. No assumption on which release label dominates; comparison uses both endpoint exterior responses. On medium elapsed times actual comparison densities are between 10^-5 and 2^19; late elapsed ≥1 cap≤2. Standard axioms only from direct `CaloricPairFarAudit.lean`, log in immutable package.

## Scope limits
The exact first-moment identity is general h>0 and d≥0. The numerical far/medium constants are for the literal two-point source width, spacing 26, positive weighted physical release response, and range r≥25. Do not use as arbitrary compact-pair estimate or full renewal/entropy contraction. Actual physical whole infinite unit-input law identification remains a separate theorem; complete original L6 requires medium signed entropy, cycle Taylor bound, actual contact/steady output bridge, stationary transport, Jensen, reflection and convex split. No full Lemma6/whole paper claim.
