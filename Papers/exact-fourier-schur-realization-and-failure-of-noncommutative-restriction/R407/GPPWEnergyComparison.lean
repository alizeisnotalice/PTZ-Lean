import R407.GPPWResolventBounds
namespace R407
open Filter Topology MeasureTheory
noncomputable section

lemma gppw_integral_exponent_comparison {p r:ℝ} (hp:0<p) (hpr:p≤r) {z:ℂ} (hz:‖z‖<1):
    (∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent z θ‖^p*gppwWeight θ)
      ≤ gppwWeightMass+∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent z θ‖^r*gppwWeight θ := by
  have hr:0<r:=hp.trans_le hpr
  have hR : Continuous (gppwResolvent z) := by
    unfold gppwResolvent
    apply continuous_const.div _ (gppwDen_ne hz)
    unfold gppwDen
    fun_prop
  have hcont (q:ℝ) (hq:0<q) : Continuous (fun θ:ℝ=>‖gppwResolvent z θ‖^q*gppwWeight θ) :=
    ((Real.continuous_rpow_const hq.le).comp hR.norm).mul gppwWeight_cont
  unfold gppwWeightMass
  rw [←intervalIntegral.integral_add (gppwWeight_cont.intervalIntegrable _ _) ((hcont r hr).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on Real.pi_pos.le ((hcont p hp).intervalIntegrable _ _)
    ((gppwWeight_cont.add (hcont r hr)).intervalIntegrable _ _)
  intro θ hθ
  have h : ‖gppwResolvent z θ‖^p ≤ 1+‖gppwResolvent z θ‖^r := by
    by_cases ha:‖gppwResolvent z θ‖≤1
    · have h1 := Real.rpow_le_rpow (norm_nonneg _) ha hp.le
      rw [Real.one_rpow] at h1
      linarith [Real.rpow_nonneg (norm_nonneg (gppwResolvent z θ)) r]
    · have h1 := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ha) hpr
      linarith
  have hh := mul_le_mul_of_nonneg_right h (gppwWeight_nonneg θ)
  linarith

lemma gppw_integral_imag_neg (p ρ:ℝ):
    (∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent (-Complex.I*(ρ:ℂ)) θ‖^p*gppwWeight θ)
    = ∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent (Complex.I*(ρ:ℂ)) θ‖^p*gppwWeight θ := by
  have h (θ:ℝ): gppwResolvent (-Complex.I*(ρ:ℂ)) θ =
      star (gppwResolvent (Complex.I*(ρ:ℂ)) θ) := by
    unfold gppwResolvent gppwDen
    simp [star_div₀,star_sub,star_mul,star_pow]
    rw [←Complex.ofReal_cos]
    simp only [Complex.conj_ofReal]
    congr 1 <;> ring
  simp_rw [h,norm_star]

#print axioms gppw_integral_exponent_comparison
#print axioms gppw_integral_imag_neg
end
end R407
