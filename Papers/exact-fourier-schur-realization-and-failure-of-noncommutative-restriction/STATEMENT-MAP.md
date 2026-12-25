# R407 Version 6 numbered statement/source map

Reference manuscript: Version 6, main.tex, SHA-256 in PAPER-SHA256.txt. The ambient paper's main Theorem 1.1, Corollary 1.2 and Theorem 1.3 are represented by theorems with actual operators and actual norms, not scalar rephrasings. The full original five numbered mathematical statements have the following proof DAGs. All references are names in namespace R407.

## Theorem 1.1, thm:image (lines 98–115)

- The quantification over closed discrete subgroups is implemented by a group Γ with injective homomorphism ρ into the special linear group (discrete matrix image), dimension ≥2, and the discrete topology / counting measure. A countable subgroup is automatic for such a matrix representation (countable_of_matRep).
- The actual semidirect product, matrix action and group law are constructed in ActualGroup, etc.; ActualG ρ is its matrix-representation realization.
- paperR407_ordinary: For every actual finite-label Schatten-p bound, constant symbol extension on the actual Haar graph is an actual Fourier multiplier with exactly the ordinary completed Schatten operator norm. The finite label condition is the equivalent dense finite-support Schatten model, not a weakened class; see ActualSchattenCore and ActualSchattenBoundedSchur.
- paperR407_constant_cb: Exact equivalence of every real cap for the constant extension and actual completely bounded Schatten bound. All finite amplification levels and rectangular finite matrix tests are included by actualSchurCbBudget_iff_rectangular; no fixed finite size.
- paperR407_quotient: Equality of entire feasible norm-budget sets for all bounded continuous ambient extensions, equality of infima, and equivalence of existence with Schur complete boundedness.
- paperR407_optimal_cb_attained: Valid cap at the stated infimum, actually attained by the constant-in-vector extension.
- Actual restriction proof: actual_restriction_finiteLabelSchurBound, amp_actual_restriction_finiteLabelSchurBound; physical shrinking frequency cells and rescaled Haar tests. No external restriction estimate is assumed.
- Actual common-domain graph: actualFourierExtension_unique, ampActualFourierExtension_unique, actualFourierExtension_on_commonGraph, ampActualFourierExtension_on_commonGraph, actual_bounded_commonHaarTrace; normal trace-Haar identification at p=2 is onto actual H=L²(G,Haar) (actualTraceTwoHaarEquiv). These prove equality on the actual bounded p-and-2 common domain, not only an isolated class of witnesses.
- Real p with 1<p<∞ is included; the completed ordinary norm theorem applies for 1≤p by Fact. Symbols are complex-valued and unrestricted except the actual indicated boundedness / continuity hypotheses.

## Corollary 1.2, cor:failure (lines 117–130)

- paperR407_free_geometry: the explicit two reduced-word generators embed faithfully in SL₂(R), in fact integer matrices; the image is closed discrete. actualHaar_both_invariant and actualHaar_isHaar give actual left and right invariant Haar measure with the literal Lebesgue-counting coordinates. Group chart and smooth operation theorem actual_group_smooth_coordinates and actualGroupFiberChart; SecondCountableTopology instance on ActualG ρ. Embedded subgroup via actualZeroEmbedding_closed and actualZeroEmbedding_discrete. The literal actualFreeGroupSymbol is continuous and has norm 1.
- paperR407_failure (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2): one fixed symbol M(v,g)=i^|g| on this actual ambient group has a finite uniform completely bounded norm budget in actual trace Lp, while FourierCoreUnbounded on the subgroup gives for every proposed bound a genuine finitely supported Fourier coefficient vector violating it. Its norm uses actual left regular shifts, operator star, real continuous functional calculus and vector trace at the identity.
- paperR407_phase_two additionally verifies the exceptional isometries at p=2.
- The GPPW fixed-i separation cited by the paper is proved within this development: gppw_actual_SchurCoreCbBounded, gppw_actual_FourierCoreUnbounded, gppw_actual_free_separation_at_i. The proof contains dimension-free all-p true finite Schatten/complex interpolation and reduced-word phase factorization; actual adjacency recurrence/trace moments/Kesten density; exact resolvent-integral estimates and actual finite Fourier witnesses. This is specifically the fixed-i specialization required by the manuscript, not a new claim of priority or all-unit-phase GPPW.
- Reference: González-Pérez, Parcet, Pérez García and Wang, Theorem B2, as attributed by Version 6.

## Theorem 1.3, thm:overlap (lines 134–147)

- paper_R407_overlap: all nonempty finite F, actual geometric local overlap equals the finite overlap supremum and reciprocal finite expansion infimum. Every natural word-ball radius R (including 0) gives 3^(-R) and c=3^(-R/2). Full group c=0.
- actual_wordBall_expansion, actual_wordBall_expansion_inf, actual_wordBall_overlap_sup, geometric_overlap_upper, signedUnion_exact_overlap, geometric_overlap_approx, localOverlap_eq_finite and localOverlap_eq_inv_expansion provide the exact independent combinatorial and actual geometric limit chain. No identification with an optimal multiplier restriction norm is asserted.

## Lemma 2.1, lem:domain (lines 171–185)

- actual_Borel_transversal, actual_domain_exists, actual_dual_orbit_isomorphism: actual Borel subset of nonsingular real matrices, unique orbit representative (bijection to nonsingular matrix space), positive Lebesgue measure, measurable inverse and genuine measure-preserving isomorphism with counting measure. The homogeneous variant homogeneous_dual_orbit_equiv constructs a dilation-invariant domain as used by the restriction proof.
- orbitDomain_sigmaFinite proves sigma-finiteness without any finite total measure assumption.
- ae_det_ne_zero, alphaAct_measurePreserving, betaAct_measurePreserving give the neglected determinant-zero set and volume-preserving actions.

## Proposition 3.1, prop:trace (lines 239–261)

- actual_VN_tensor_bicommutant, actual_VN_tensor_realization: genuine left regular representation conjugated by actual partial Fourier and orbit coordinate isometries; operator double commutant identified with the actual tensor algebra (not an assumed field norm).
- localizedTraceWeight is the extended nonnegative localized diagonal trace of actual bounded operators on the true orbit Hilbert space. localizedTraceWeight_corner gives |E| on diagonal matrix corner; finiteOrbit_trace_Plancherel is the true Plancherel identity. localizedTraceWeight_normal, localizedTraceWeight_add, localizedTraceWeight_tracial_general, localizedTraceWeight_faithful_positive and localizedTraceWeight_semifinite prove normality, positivity/additivity, traciality, faithfulness and semifiniteness of that weight.
- actualTraceMoment and ActualTraceLpCore use genuine positive spectral CFC of T* T and this trace; ActualTraceLpCompletion is the usual finite-norm core completion. actualTraceBochnerEquiv is an onto complex linear isometry from the trace Lp completion to the actual Bochner Lp of completed Schatten class for arbitrary 1≤p; actualTraceBochnerEquiv_on_simple verifies that it is the literal field map on finite-support finite-rank measurable matrix fields. This proves the integrated trace moment on the dense core and extends it by norm completion; no normalized trace factor is inserted.
- actualFullAmplifiedBochner on Γ×AmpCyclic l gives all positive finite matrix amplifications; ampReassoc_preserving, amp_matrixUnit_action and everyAmplifiedSimplePNorm_eq identify amplified trace with the ordinary unnormalized finite matrix trace. actualAmplifiedAmbient_norm_eq gives the true amplified ambient norm.
- actual_integrated_diagonal_trace gives the literal full identity, for EVERY positive bounded member Y of the actual tensor VN:
  localizedTraceWeight D hD Y = ∫⁻ x:D, ∑'t:Γ, actualPositiveDiagonal D hD Y t x.
  The diagonal is constructed from actual finite-cell localized orbit Hilbert operator matrix entries, using a countable Lebesgue exhaustion; actualPositiveDiagonal_local proves the global diagonal agrees a.e. with the actual extracted entry on every finite-measure cell, and actual_local_diagonal_nonnegative/actual_local_diagonal_inner prove positivity and equality with the actual localized scalar products. The theorem establishes equality with integrated diagonal trace, including infinite values, not merely equality on simple fields.
- The positive trace is constructed in Lean by its finite-cell diagonal supremum and identified with the literal integrated diagonal trace; the trace Lp spaces by norm completion, rather than by an independent type of unbounded affiliated operators. This is the standard completion realization of the same Lp spaces; arbitrary bounded finite-trace operators are included, not merely finite-rank matrices. The normalized and extended traces are not confused.
