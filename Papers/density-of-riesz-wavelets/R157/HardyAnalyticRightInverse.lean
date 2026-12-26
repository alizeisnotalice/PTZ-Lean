import R157.HardyAnalyticMatrix
namespace R157
open Set Filter Metric
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 1000000
variable {m n k:ℕ}

lemma boundedHardyMultiplier_apply (P:HardyMatrixData m n)(C:ℝ)(hC:0 ≤ C)
    (hBound:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)(a:HardySeq (VChannel n))(j:ℕ):
    boundedHardyMultiplier P C hC hBound a j=actionConvolution P.coeff a j:=rfl
lemma boundedHardyMultiplier_series (P:HardyMatrixData m n)(C:ℝ)(hC:0 ≤ C)
    (hBound:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)(a:HardySeq (VChannel n))
    {z:ℂ}(hz:‖z‖<1):
    vectorSeries (boundedHardyMultiplier P C hC hBound a) z=
      hardySymbol P.coeff z (vectorSeries a z):=by
  change vectorSeries (actionConvolution P.coeff a) z=_
  exact actual_Hardy_product_series P a hz

lemma vectorSeries_injective (a b:HardySeq (VChannel m))
    (h:∀z:ℂ,‖z‖ < 1 → vectorSeries a z=vectorSeries b z):a=b:=by
  apply lp.ext
  apply general_power_series_unique (fun n=>a n) (fun n=>b n)
    (fun r hr hr1=>lpVector_abs_radial a hr hr1)
    (fun r hr hr1=>lpVector_abs_radial b hr hr1)
  intro z hz
  exact h z (by simpa [Metric.mem_ball,dist_zero_right] using hz)

/-- Analytic product identities give literal bounded operator product
identities on the true unilateral coefficient spaces. This is an
exact right-inverse receiver; it does not infer a Corona solution
from a row condition alone. -/
theorem actual_Hardy_right_inverse (P:HardyMatrixData m n)(Q:HardyMatrixData n m)
    (C D:ℝ)(hC:0 ≤ C)(hD:0 ≤ D)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)
    (hQ:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖ ≤ D)
    (hRight:∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,
      hardySymbol P.coeff z (hardySymbol Q.coeff z v)=v):
    (boundedHardyMultiplier P C hC hP).comp (boundedHardyMultiplier Q D hD hQ)=
      ContinuousLinearMap.id ℂ (HardySeq (VChannel m)):=by
  apply ContinuousLinearMap.ext
  intro a
  apply vectorSeries_injective
  intro z hz
  rw [ContinuousLinearMap.comp_apply,boundedHardyMultiplier_series P C hC hP _ hz,
    boundedHardyMultiplier_series Q D hD hQ _ hz,ContinuousLinearMap.id_apply,hRight z hz]

/-- In the square case a uniform row lower bound and bounded symbol
produce a genuine two-sided invertible unilateral multiplier, with
the exact upper and inverse norm budget. -/
theorem actual_square_unilateral_invertible (P:HardyMatrixData m m)
    (C:ℝ)(hC:0 ≤ C)(hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)
    {c:ℝ}(hc:0<c)(hRow:∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,
      c*‖v‖ ≤ ‖(hardySymbol P.coeff z).adjoint v‖):
    ∃Q:HardyMatrixData m m,∃hQ:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖ ≤ c⁻¹,
      (boundedHardyMultiplier P C hC hP).comp (boundedHardyMultiplier Q c⁻¹ (inv_nonneg.mpr hc.le) hQ)=1∧
      (boundedHardyMultiplier Q c⁻¹ (inv_nonneg.mpr hc.le) hQ).comp (boundedHardyMultiplier P C hC hP)=1∧
      ‖boundedHardyMultiplier P C hC hP‖ ≤ C∧
      ‖boundedHardyMultiplier Q c⁻¹ (inv_nonneg.mpr hc.le) hQ‖ ≤ c⁻¹:=by
  obtain ⟨Q,hBoth⟩:=actual_square_Hardy_analytic_inverse P hc hRow
  let hQ:=fun z hz=>(hBoth z hz).2.2
  refine ⟨Q,hQ,?_ ,?_ ,(boundedHardyMultiplier_norm_characterization P C hC hP).1,
    (boundedHardyMultiplier_norm_characterization Q c⁻¹ (inv_nonneg.mpr hc.le) hQ).1⟩
  · apply actual_Hardy_right_inverse P Q C _ hC (inv_nonneg.mpr hc.le) hP hQ
    intro z hz v
    change (hardySymbol P.coeff z*hardySymbol Q.coeff z) v=v
    rw [(hBoth z hz).2.1]
    rfl
  · apply actual_Hardy_right_inverse Q P _ C (inv_nonneg.mpr hc.le) hC hQ hP
    intro z hz v
    change (hardySymbol Q.coeff z*hardySymbol P.coeff z) v=v
    rw [(hBoth z hz).1]
    rfl
end
end R157
