# R324 / Hexagon 2612.07289v2 — full source theorem, all p
This source-only Lean 4.20 / Mathlib 4.20 package formalizes the complete published Theorem 2.1 (equation (2), PDF pp.1–2) using the actual physical operator (equation (1)). Theorems:
* R324.R324_Theorem2_1_all_p: all integer dimensions d=n+2, every real 1<p<∞ and q>2, measurable complex data with genuine finite Lp moment, measurable angular Ω with mean zero against the genuine normalized Euclidean sphere probability law, finite Luxemburg norm as the actual infimum of admissible positive scales; full real positive truncation radii, exact source disjoint intervals and strict threshold jumps. Finite dimension-free constants sourceMaxCp p, sourceJumpCp p and sourceVariationCp p q. Measurable principal limit P with p-only bound and strong Lp convergence of true outer-infinite tails.
* R324.R324_Theorem2_1_eq2_all_p: exact summed Lp norms of maximal truncation, q-variation and sup over all real λ>0 of λ sqrt(Nλ), bounded by sourceNormCpq p q * actual angular Luxemburg norm * actual input Lp norm. The moment formulations use squared maximal/variation definitions and then p/2 power, exactly equivalent to source positive quantities; jump strict count is multiplied by λ² before p/2 power.
* R324.R324_Theorem2_1_tail_all_p: on a common full-measure set every real positive inner radius has actual R→∞ outer limit, equal variation and jump paths up to a constant, true ε↓0 PV.
* R324.sourceNormCpq_finite, sourceMaxCp_finite, sourceVariationCp_finite, sourceJumpCp_finite: finite constants independent of n. Maximal is obtained from q=3 full variation via one genuine two-point disjoint interval, hence p-only. Jump uses fixed q=3 as auxiliary parameter, hence p-only. Real data are covered as complex-valued functions with zero imaginary parts.
Proof includes rather than assumes planar cancellation estimates: true heat path M/V/J all p, physical rough annular vector positivity/duality, actual Fourier low/high offset decay, modified doubled Gaussian band 4D−D+, exact heat boundary/synthesis, split-threshold interpolation, genuine weighted finite jump sum and angular LlogL atoms, physical all positive real radii and arbitrary bounded measurable data (no integrability assumption on each Fubini slice). The checked PlanarFiniteVariationAt and PlanarFiniteJumpAt propositions are discharged for every p>1. Exact Haar frame, sphere normalization (sphereLaw_unique proves uniqueness among Euclidean rotation-invariant probability supported on unit sphere), angle law, frame Orlicz cost, actual nonlinear jump averaging and variation Minkowski; then arbitrary measurable Lp input by weighted Tonelli/clip/Fatou; local absolute annulus integrability for all radii simultaneously; dense nested radial grids; actual outer tail and strong PV.
The later optional standalone family square-max averaging proof and redundant max-frame route are not prerequisites: full M follows from q=3 variation. Only recursively imported verified source modules included; no custom axioms/sorry/admit. Direct audit counts 62 standard-only declarations. This freeze is a kernel-verified source package, not a claim of human peer review or proof of unrelated external works. Independent clean replay completed: see ROOT-STATEMENT-AUDIT.md; 7092 jobs and 62 direct standard-only checks, plus separately verified 5 MemLp adapter checks.
Replay: lake build ; lake env lean R324/FullAllPSourceAudit.lean .
Public statement source preserved exact PDF 2612.07289v2.pdf and text 2612.07289v2.txt. This formalization proves key analytic inputs directly, does not trust Ding–Hong–Liu theorem or MSZ as axioms.
New source modules relative to preceding all-p dyadic long checkpoint:
- R324.ActualAllPLuxemburg
- R324.ActualAllPSourceBudgets
- R324.ActualAngularFiniteAllLp
- R324.ActualAngularLocalGoodLp
- R324.ActualAngularUnboundedLp
- R324.ActualContinuumAllLp
- R324.ActualFullMaxFromVariation
- R324.ActualInfiniteTailLp
- R324.ActualLlogLShortLp
- R324.ActualLlogLShortMVJ
- R324.ActualPlanarPhysicalAllLp
- R324.ActualPlanarRawAllLp
- R324.ActualPlanarTransferAllLp
- R324.ActualPrincipalValueAllLp
- R324.ActualRadiiGaugeGeometry
- R324.ActualShortAngularAtomsLp
- R324.ActualShortAngularLinearity
- R324.ActualShortDisjointLp
- R324.ActualShortErrorAllLp
- R324.ActualSourceDisjoint
- R324.ActualSourceDisjointAllLp
- R324.ActualSourceTailAllLp
- R324.FullAllPSourceAudit
