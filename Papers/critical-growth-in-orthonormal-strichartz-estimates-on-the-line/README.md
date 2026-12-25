# R367 Version 6 — all numbered results and actual interpretation

**Verified — all numbered statements, independent build and axiom audit.**

Source-only reproducible Lean 4 package for *Critical Growth in Orthonormal
Strichartz Estimates on the Line*, Version 6. The manuscript itself is not
modified.

## Numbered statements
| Manuscript | Actual Lean declaration | Scope |
|---|---|---|
| Theorem 1.1 finite crossover | R367.theorem_1_1, R367.main_crossover | All integers N≥1, all real β∈[3/2,2], true complex L²(R) orthonormal families, arbitrary complex coefficient vectors, actual L² in time of spatial essential sup; positive universal upper/lower constants. Endpoint rate uses sqrt(log(1+N)). |
| Theorem 1.1 strict-range asymptotic | R367.theorem_1_1_asymptotic | All 3/2≤β<2, actual Cβ = sup_N CβN. |
| Introduction subcritical and endpoint statements | R367.all_subcritical_constants, R367.Cβ_endpoint_unbounded | Uniform constants for all β∈[1,3/2] and N≥1; actual C₂=∞. |
| Lemma 2.1 | R367.lemma_2_1, R367.manuscript_lemma_2_1_corollary_2_2 | Actual arbitrary measurable complex weighted dispersive kernel, a.e. domination, W≥0 measurable on R², true square-integrable time marginal w without assumed finite total mass. Existence of bounded actual kernel-form operator by Riesz, actual compactness, and square prefix of true zero-based standard singular approximation numbers. |
| Corollary 2.2 | R367.corollary_2_2, R367.manuscript_lemma_2_1_corollary_2_2 | All real 2<q≤3 with the actual infinite Schatten-q sum over the same compact operator's singular approximation numbers. |

## Exact mathematical interpretation
- R367F.actualFourierL2 is the proved actual unitary real-line Fourier
  transform (not assumed). R367.physical_CβN_eq identifies the input-frequency
  version with the actual physical-space least constant, and
  R367.physicalEvolution_ae_fixed_time identifies the joint measurable
  solution with the genuine multiplier exp(-4π²itξ²) followed by inverse
  Fourier transform at almost every time. The physical convention is the
  usual unitary e^{-2πixξ} Fourier transform. The fixed-time and joint
  interpretations are explicitly connected.
- R367.least_CβN_admissible proves the infimum truly is an admissible
  constant, not just a candidate parameter. R367.actual_density_upper and
  R367.actual_packet_mixed_lower prove actual bounds for the density. Lower
  examples use actual disjoint normalized energy intervals, exact
  orthonormality, positive physical-time amplitude via cosine, continuity
  and essential-sup, and actual discrete Hölder witnesses.
- R367.GeneralKernelWeight.w_ae_integral identifies the real marginal with
  the true spatial Bochner integral of W² almost everywhere;
  R367.GeneralKernelWeight.w_L2_energy identifies the scalar energy in the
  bound with its actual squared L² norm. R367.majorantKernel_rpow identifies
  the exact |t-s|^{-1/2} envelope.
- R367.DispersiveKernel.operator_pair gives the actual complex kernel
  pairing on Lebesgue product measure for every pair of L² vectors, and
  the proof establishes absolute integrability. No operator or boundedness
  is assumed. R367.singularApprox is operator-norm distance to rank≤n
  bounded linear maps, the standard approximation characterization of
  compact-Hilbert singular values used in the manuscript. The exact
  equivalence of the finite-span rank constraint with a finite-dimensional
  range and its dimension is proved in R367.rankAtMost_iff_finrank.
  R367.singularApprox_antitone proves decreasing order. Compactness is
  established by norm approximation with genuine finite-rank maps. The
  approximation characterization is used directly; no infinite
  singular-vector expansion is postulated.
- The upper proof uses actual non-atomic time-energy dyadic cuts and true
  Carleman cross-kernel estimates, actual weighted diagonal tail,
  orthonormal Bessel product tensors, finite compression Gram and finite
  rank approximation. The paper's initial Hardy–Littlewood–Sobolev bound
  is replaced by the separately proved geometric sum of later cross-cut
  energies. All numbered statements and conclusions have the same
  quantifiers and are proved without assumed main conclusion. Constants
  are explicit absolute factors and need not coincide with manuscript
  unspecified implicit constants.

## Verification
Direct Lean compilation of both ActualFull.lean and ActualCompleteAux.lean
exited 0; 17+14 new transitive theorem axiom audits and 13 base audits contain
only standard Lean axioms propext, Classical.choice, Quot.sound. No sorry,
admit or added axioms in source. Version pin: Lean/mathlib v4.20.0, exact
dependency commits recorded by lake-manifest.json. Build and audit logs are
included. Reproduce with ./replay.sh (requires network/cache or separately
prepared pinned Mathlib). An independent source-only rebuild of this package (using pinned dependency cache)
completed successfully: 6809 tasks on 2026-12-26; the separate Audit.lean
run checked 31 statements with only the standard three axioms.
