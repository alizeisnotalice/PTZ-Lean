# Candidate PTZ formalization tool: Real-parameter law lifting with true measure identification

**Receiver and invariant.** For a one-parameter family of nonnegative probability laws whose tail admits a monotone invertible clock, lock the actual measure via a transport of a verified base law. Prove the family equality to Lebesgue density (or the intended reference probability law) independently using measure uniqueness on real intervals. Extending a theorem from integer reciprocal parameters to a continuum then requires all the actual analytic hypotheses of the downstream receiver, not mere interpolation of an existing scalar formula.

**R193 concrete proof.** Map Exp(1) by z ↦ (1−exp(−θ z))/θ for θ>0 and the identity at θ=0. Its actual survival is max(0,1−θt)^(1/θ) for t>0. FTC proves the corresponding density on the open positive support; Measure.ext_of_Iic and ENNReal real-value injectivity on finite measures identify the density measure, without edge-case atoms at θ=1. The affine memoryless identity gives the actual conditional law by measure uniqueness. The identity S=(1−θw)f feeds the exact Stein integration-by-parts recurrence. A derivative at zero gives the real CDF-ratio limit; the scalar clock receiver then proves the global supremum and both limits, yielding the genuine integral statement.

**Gates.**
1. Exact original parameter domain (including degenerate θ=0, θ=1).
2. Base probability, measurability, positivity and actual map law.
3. Actual density/tail identification, support truncation and moment existence; no assumption of downstream inequality.
4. Exact real conditional law, transformation, Stein recurrence and limit transfer.
5. Match actual original objective, not only a scalar surrogate. Prove special-case law equality to previously certified models.
6. Audit the closed endpoint declaration and independent expanded target; report inherited proof and new proof separately.

**Scope limits.** This method does not imply the general Fradelizi Borel-set inequality, nor does it eliminate arbitrary moment-integrability conditions. The R193 polynomial dilation is verified separately. Non-monotone clocks and densities with atoms require separate proof.

**Reproducers.** R193/ActualModel.lean, ActualThetaLaw.lean, ActualThetaAffine.lean, ActualPublicV3.lean, and independent audits/R193PublicV3Check.lean.
