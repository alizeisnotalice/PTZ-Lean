import R136.BVWeightedTruncation
import R136.BVLevelLocalityAction
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma BVTest_L1_le_L2 {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (φ:BVTestSpace d):
    (∫ x,|φ.1 x| ∂μ) ≤ (μ univ ^ (1/2:ℝ)).toReal*‖BVTestL2 μ φ‖:=by
  have hL:=BVTestSpace_memLp μ φ
  have hI:=hL.integrable (by norm_num)
  have H:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=μ) (p:=1) (q:=2) (by norm_num) hL.1
  have H0:eLpNorm (φ:BVSpace d→ℝ) 1 μ=∫⁻ x,ENNReal.ofReal |φ.1 x| ∂μ:=by
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp only [←ofReal_norm_eq_enorm,Real.norm_eq_abs]
  rw [H0,←ofReal_integral_eq_lintegral_ofReal hI.abs (Eventually.of_forall fun _=>abs_nonneg _)] at H
  have Htop:eLpNorm (φ:BVSpace d→ℝ) 2 μ * μ univ ^ (1/1 - 1/(2:ℝ)) < ⊤:=
    ENNReal.mul_lt_top hL.2 (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_lt_top _ _).ne)
  norm_num at H
  have H':=ENNReal.toReal_mono
    (ENNReal.mul_lt_top hL.2 (ENNReal.rpow_lt_top_of_nonneg (by norm_num:0≤(1/2:ℝ)) (measure_lt_top μ univ).ne)).ne H
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _=>abs_nonneg _),ENNReal.toReal_mul,mul_comm] at H'
  rw [BVTestL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
  exact H'

lemma abs_hardMin_identity (x:ℝ):|x|= -(min x 0 + min (-x) 0):=by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,min_eq_left h,min_eq_right (by linarith:0 ≤ -x)];ring
  · rw [abs_of_nonneg h,min_eq_right h,min_eq_left (by linarith: -x≤0)];ring

lemma absolute_weighted_action {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (v:BVSpace d):
    |∫ x,|u x| *fderiv ℝ φ x v| ≤ 2*‖v‖*(∫ x,|φ x| ∂G.mass):=by
  have H1:=hardMin_weighted_action hu G 0 φ hφ hK v
  have H2:=hardMin_weighted_action hu.neg (negativePolar G) 0 φ hφ hK v
  change |∫ x,min (-u x) 0*fderiv ℝ φ x v| ≤ ‖v‖*(∫ x,|φ x| ∂G.mass) at H2
  have h1:=local_test_product_integrable (lipOne_localIntegrable hu (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v
  have h2:=local_test_product_integrable (lipOne_localIntegrable hu.neg (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v
  have he:(∫ x,|u x| *fderiv ℝ φ x v)= -((∫ x,min (u x) 0*fderiv ℝ φ x v)+(∫ x,min (-u x) 0*fderiv ℝ φ x v)):=by
    change (∫ x,|u x| *fderiv ℝ φ x v)= -((∫ x,min (u x) 0*fderiv ℝ φ x v)+(∫ x,min ((-u) x) 0*fderiv ℝ φ x v))
    rw [←integral_add h1 h2,←integral_neg]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change |u x| *fderiv ℝ φ x v= -(min (u x) 0*fderiv ℝ φ x v+min (-u x) 0*fderiv ℝ φ x v)
    rw [abs_hardMin_identity (u x)]
    ring
  rw [he,abs_neg]
  apply (abs_add_le _ _).trans
  linarith only [H1,H2]

/-- Absolute value of a genuine BV function has an actual finite derivative
absolutely continuous with respect to its original variation. -/
theorem actualBV_absolute_polar {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∃ H:PolarGradient univ (fun x=>|u x|),H.mass≪G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hAbs:LocallyIntegrable (fun x=>|u x|) volume:=by simpa only [Real.norm_eq_abs] using locallyIntegrableOn_univ.mp (hu.locallyIntegrableOn univ).norm
  apply actualGradient_of_L2_actions G.mass (fun x=>|u x|) hAbs
  intro i
  let C:ℝ:=2*(G.mass univ ^ (1/2:ℝ)).toReal
  refine ⟨C,by positivity,?_⟩
  intro φ
  let v:=EuclideanSpace.single i (1:ℝ)
  change ‖-(∫ x,|u x| *fderiv ℝ φ.1 x v)‖ ≤ C*‖BVTestL2 G.mass φ‖
  rw [norm_neg,Real.norm_eq_abs]
  have H:=absolute_weighted_action hu G φ.1 φ.2.1 φ.2.2 v
  have hv:‖v‖=1:=by simp [v]
  rw [hv,mul_one] at H
  exact H.trans (by unfold C;nlinarith [BVTest_L1_le_L2 G.mass φ])

end
end R136
