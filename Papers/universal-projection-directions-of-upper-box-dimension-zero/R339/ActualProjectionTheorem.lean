import R339.CSWZActualCriticalImprove
import R339.CSWZCriticalReblock
import R339.CSWZCriticalToGeneral
import R339.CSWZAffineNormalization

namespace R339.CSWZ
open R339.Actual MeasureTheory
noncomputable section

/-- Actual critical exponent zero, with no assumed improvement. -/
theorem actual_critical_zero {B k m:ℕ}(hB:0 < B)(hk:0 < k)(hm:0 < m){s:ℝ}(hs:0 < s)(hs1:s ≤ 1):
    CriticalFurst B k m s 0:=
  actual_critical_reblock hB
    (criticalFurst_zero_of_selfImprovement s (actual_critical_selfImprovement k m hk hm hs hs1))

/-- The original finite affine-plane Furstenberg estimate on any positive block size. -/
theorem actual_affine_furstenberg (B k m:ℕ)(hB:0 < B)(hk:0 < k)(hm:0 < m):
    LiteralAffineFurstenbergInput B k m:=
  literalAffine_of_critical_zero hB hk hm (fun _=>actual_critical_zero hB hk hm)

/-- Exact Theorem 1.1 of the submitted R339 manuscript: one genuine
non-atomic Grassmann probability supported on a compact set of upper
box dimension zero, universal for all finite nonzero measures and all
analytic sets. Both previously exposed literature inputs are supplied
by fully internal Lean proofs. -/
theorem actual_grassmann_full_law (k m:ℕ)(hk:0 < k)(hm:0 < m):
    ∃ν:Measure (Param ((k+m)*(k+m))),GrassmannLawSupport k m ν∧
      UniversalMeasureProperty k m ν∧UniversalAnalyticSetProperty k m ν:=
  actual_grassmann_law_of_affine_furstenberg hk hm (show 3 ≤ (3:ℕ) by decide)
    (actual_affine_furstenberg 3 k m (by decide) hk hm)
end
end R339.CSWZ
