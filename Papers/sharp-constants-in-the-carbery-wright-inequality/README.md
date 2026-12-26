# R193 — full actual Lean formalization, public Hexagon v3
Exact source lock: source-lock/SOURCE-LOCK.md. The target is the public preprint https://hexagonmath.org/2612.07286v3, not just the initial intermediate scalar certificate. The 50 Lean modules plus umbrella prove the three numbered results with actual measures, true polynomial inputs, and all parameters; no external geometric dilation theorem is a premise.

## Original numbered statements
| Public statement | Kernel declaration(s) and interpretation |
|---|---|
| Theorem 1.1 | R193.Actual.actual_theorem_1_1: the four actual isLeast statements in the scalar and joint real Banach polynomial classes, both log-concave probability and normalized-volume full-dimensional compact convex body in n≥1. All integers k≥1, all real r,u>0, actual finite total-degree-bounded polynomial on ℝⁿ, finite moment and positive N_r. The original coefficient with actual model moments is exact, including k=1 and fixed-dimensional sharpness. The model simplex law realization and scalar witnesses are proved, not postulated. Upper bounds are universe-polymorphic; joint least statements quantify Type0 Banach targets. actual_logConcave_constant_formula gives the Gamma-only expression in the abstract. |
| Lemma 2.1 (Common tail envelope) | R193.Actual.actual_lemma_2_1_logConcave and actual_lemma_2_1_body: actual probability-space CDF quantile with p∈(0,1), nonzero positive t, stochastic domination at every real threshold by the exact Chebyshev envelope. The _at forms prove domination for any positive quantile satisfying the given equation. The full geometric comparison is proved through actual_FradeliziExpBridge and actual_FradeliziBodyBridge. |
| Proposition 4.1 | R193.actual_public_proposition_4_1: for each real 0≤θ≤1, r>0, genuine probability law with survival Sθ and the asserted Lebesgue density; actual expectation of (pF_t(W))^r for t>0 and t<1/θ when θ>0, supremum equals max(1,2^r∫w^r dμθ). This includes all real nonreciprocal parameters, not only the two model laws. |

## Actual-object and proof-route fidelity

- ActualLaw, ActualGeometry define true Lebesgue laws, true normalized volumes, finite multi-index coefficient polynomial evaluation, exact Gamma/Beta moment identities and actual simplex marginal.
- Original geometric dilation is established from actual localization (including compact weak limits, real line and point degeneration, log-concavity and positive power-concavity, genuine affine geometry, measurable-set transfers), not from a field assuming the conclusion.
- ActualModel takes Exp(1) and maps z ↦ (1−exp(−θz))/θ, with the θ=0 branch exactly z. modelMeasure_eq_density identifies this as the true density law, via interval-tail integration and finite-measure uniqueness. modelMeasure_survival, modelMeasure_stein, and theta_conditional_law establish the actual survival, moments, Stein recurrence and conditional affine law. They are not model premises.
- ActualThetaAffine reuses the already proved clock supremum mechanism, proves the quantile ratio limit for all real θ and both endpoint lower limits, yielding the actual global supremum. ActualPublicV3 writes the expectation directly in the manuscript notation and proves modelMeasure_zero_eq and modelMeasure_inv_nat_eq identifying the two prior model laws. 
- The broader general-Borel-set Fradelizi dilation theorem is not declared a result of this package; the exact polynomial comparison needed here is independently proved. For the original version, see historical proof provenance (older intermediate statuses there are superseded by its final section and the present public-v3 map). No manuscript changes made.

## Reproduction

Pinned Lean v4.20.0 and Mathlib c211948581bde9846a99e32d97a03f0d5307c31e; all dependency revisions in lake-manifest.json.

    lake exe cache get
    lake build R193
    lake env lean audits/R193ActualCheck.lean
    lake env lean audits/R193PublicV3Check.lean
    shasum -a 256 -c SHA256SUMS

Prefer the frozen manifest over an update; standard mathematical axioms only. Audit outputs are included. Original 46 modules have independently replayed source equality; the public-v3 additions are separately audited and the full package is for root's independent clean replay.

## Attribution
R193/ActualPrekopaLeindler.lean contains an Apache-2.0-attributed port; its copyright and provenance are retained in-file and in source-lock/previous-provenance.md, with LICENSE-APACHE-2.0. No otherwise external code added in the public-v3 additions. This is a formal proof result, not a peer-review or priority determination.
