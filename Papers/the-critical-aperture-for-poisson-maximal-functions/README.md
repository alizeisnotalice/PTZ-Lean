# The Critical Aperture for Poisson Maximal Functions — Lean 4 formalization (R263)
   
This source package proves all three claims of Theorem 1.1 of the approved Version 3 manuscript, *The Critical Aperture for Poisson Maximal Functions*, Peng–Tang–Zheng. The local manuscript's exact SHA-256 is
`35f1da42d1e1929bd8090ef6746ce304e040801e50b3c8a1b82fcdb59e7d1043`.
The superseded conditional `R263Setup` / `SubordinationUpperHyp` statements are not included.

## Reproduction

Lean 4 v4.20.0, Mathlib v4.20.0 (exact Git revision c211948581bde9846a99e32d97a03f0d5307c31e). From a clean extracted source folder, with Elan installed:

~~~sh
lake exe cache get
lake build
lake env lean AuditR263.lean
~~~

If cache retrieval is unavailable, build Mathlib from the pinned manifest. `MODULES.txt` lists all local source modules in topological order. No binary certificates, custom trusted axioms, private solver, or external inference calls are needed. For a serial replay using the Mathlib cache, use:
~~~sh
sh replay-serial.sh
~~~
The final script performs a full source compile and the named audit.

## Exact scope

* `R263.Space d` is `Fin d → ℝ`, paired with actual Lebesgue measure and the Euclidean length `sqrt (∑ i, x i^2)`, not the product sup norm. `poissonKernel` is the real Gamma-normalized Poisson density; `poissonP` is its actual complex Bochner integral.
* `coneMax α f x` takes the supremum over **every** real (t>0) and every center (y) with Euclidean (|y-x|≤αt), including the boundary and α=0. It is Borel measurable on each actual (L^p) input, finite almost everywhere, and respects a.e. equality of input functions. `poissonNorm` equals the infimum of all constants in the ordinary strong (L^p) bound, including the real-valued representative of the output.
* `paper_main_theorem`: for every real (p>1) and every finite nonnegative aperture sequence, there is a finite uniform norm bound if and only if the extended nonnegative-real limsup of apertures is strictly below (sqrt{p-1}). Extended limsup correctly includes sequences unbounded above. All dimensions are quantified (including the harmless dimension zero).
* `paper_quantitative_critical`: for each (p>1) there are constants (T_0≥1) and (c_p>0), uniform in both aperture and dimension, giving (‖N_α‖≥c_p T^{1/(2p)}) whenever (T=min(sqrt d,|p-1-α^2|^{-1})≥T_0). In the equal-threshold case, `criticalT` is exactly (sqrt d), faithfully implementing (1/0=+infty). This produces the literal (d^{1/(4p)}) endpoint.
* `paper_supercritical`: for any fixed (p>1, α≥0, α^2>p-1), there exists (c>0) with (‖N_α‖≥exp(cd)) for all sufficiently large (d).
* The displayed nonsharp constants in the auxiliary dimension-free upper-bound argument are obtained by an alternative fully verified heat-time average/Hopf argument (the constants are larger than the manuscript's convenient Stein/ergodic constants). The aperture threshold and both lower-bound exponents are unchanged. No claim of a sharp constant in the upper estimate is made.

## Proof map

| Manuscript | Actual formalization and receiver |
|---|---|
| §2 normalized subordination | `ActualKernel.kernel_subordination`, `poissonDensity_mass`, `poissonPos_subordination` |
| §2 joint Hölder/moment | `ActualJoint.joint_moment_bound`, `ActualHolder.actual_joint_holder` |
| §2 vertical/comparison (alternative genuine Hopf proof) | `HeatHopf.hopf_weak_local`, `HeatContinuousMax.heatContinuousMax_energy`, `poisson_vertical_pointwise`, `ActualNorm.subcritical_energy`, `finite_dim_bound_actual` |
| §3 shell integral and cone geometry | `RadialMeasure.radial_integral`, `AngularIntegral.angular_integral`, `ActualShell.actual_shell_integral`, `RadialRotation.exists_radial_rotation` |
| §3 positive phase | `LowerBound.exists_pos_centralPhase_above_threshold`, `SupercriticalActual.supercritical_rectangle`, `SupercriticalActual.supercritical_actual` |
| §4 rectangle/phase/prefactor | `CriticalRectangle.centralPhase_lower`, `ShellPhase.critical_rectangle_phase`, `ShellAmplitude.shellAmplitude_identity`, `critical_prefactor` |
| §4 actual annuli and output energy | `AnnulusOutput.annulus_cone_local_lower`, `AnnulusEnergyLower.radial_annulus_norm_lower`, `critical_lower_actual` |
| All-real-radius actual norm | `ActualContinuity.poissonP_continuousAt`, `coneMax_lowerSemicontinuous`, `poissonNorm_eq_strongNorm`, `coneMax_real_Lp_norm`, `coneMax_congr_ae` |
| Theorem 1.1 | `PaperTheorem.paper_main_theorem`, `paper_quantitative_critical`, `paper_supercritical` |

All Lean declarations are in namespace `R263`; module prefixes in the table designate source files. See `AuditR263.lean` for exact statements and axiom checks. The already-proved actual Gaussian/heat kernel support is included in `R245/`, with the same pin. The main proofs are unconditional kernel proofs.

## Independent verification
On 2026-12-26, a separate clean source-only serial replay of all 40 listed local modules completed with exit code 0, including a separately rerun audit showing 47 declarations with only standard Lean axioms. The exact three Theorem 1.1 clauses and the ordinary strong Lp norm were checked against approved V3. The copied R245 modules are already-proved prerequisites only, not a claim that the separate R245 manuscript is fully verified. No paper edits or external peer review claimed.
