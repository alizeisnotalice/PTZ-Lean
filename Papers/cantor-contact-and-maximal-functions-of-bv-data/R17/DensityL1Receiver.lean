import R17.WeightedPotential
import R17.KernelExplicit

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {Y Z:Type*} [MeasurableSpace Y] [MeasurableSpace Z]
variable (ν:Measure Y) (μ:Measure Z) [SFinite μ] [SFinite ν]

/-- The literal p=1 Tonelli receiver for actual signed densities. Unlike
the p>1 moment receiver, this incurs no power or interpolation loss. -/
theorem signed_density_L1 {K:Z×Y→ℝ} (hK:Measurable K)
    {β:Y→ℝ} (hm:Measurable β) (hβ:Integrable β ν)
    {S:Set Y} (hS:MeasurableSet S) (hs:Function.support β⊆S)
    {C:ℝ≥0∞} (hC:∀y∈S,(∫⁻ z,ENNReal.ofReal |K (z,y)| ∂μ)≤C):
    (∫⁻ z,ENNReal.ofReal |∫ y,K (z,y)*β y ∂ν| ∂μ)≤
      C*ENNReal.ofReal (∫ y,|β y| ∂ν) := by
  let η:=ν.withDensity (fun y=>ENNReal.ofReal |β y|)
  letI:IsFiniteMeasure η:=isFiniteMeasure_withDensity (densityAbs_finite ν hβ).ne
  let F:Z×Y→ℝ≥0∞:=fun q=>ENNReal.ofReal |K q|
  have hF:Measurable F:=hK.abs.ennreal_ofReal
  have H:∀z,ENNReal.ofReal |∫y,K (z,y)*β y ∂ν|≤∫⁻ y,F (z,y) ∂η:=by
    intro z
    have Ha:=enorm_integral_le_lintegral_enorm (fun y=>K (z,y)*β y) (μ:=ν)
    simp only [←Real.norm_eq_abs,ofReal_norm_eq_enorm] at ⊢
    refine Ha.trans_eq ?_
    unfold η F
    have hKz:Measurable (fun y:Y=>ENNReal.ofReal |K (z,y)|):=(hK.comp (measurable_const.prod_mk measurable_id)).abs.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul ν hm.abs.ennreal_ofReal hKz]
    apply lintegral_congr
    intro y
    rw [←ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_mul,ENNReal.ofReal_mul (abs_nonneg _),mul_comm]
    rfl
  refine (lintegral_mono H).trans ?_
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have Hb:∀ᵐ y∂η,(∫⁻ z,F (z,y) ∂μ)≤C:=by
    filter_upwards [densityAbs_ae_support ν hS hs] with y hy
    exact hC y hy
  refine (lintegral_mono_ae Hb).trans_eq ?_
  rw [lintegral_const,densityAbs_mass ν hβ]

/-- Genuine zero-integral density cancellation before the p=1 Tonelli
receiver. The section integrability is explicit, not assumed as a
replacement for the conclusion. -/
theorem signed_density_L1_cancel {K:Z×Y→ℝ} (hK:Measurable K)
    {β:Y→ℝ} (hm:Measurable β) (hβ:Integrable β ν)
    (h0:∫ y,β y ∂ν=0) {S:Set Y} (hS:MeasurableSet S) (hs:Function.support β⊆S)
    {C:ℝ≥0∞} (z₀:Y)
    (hI:∀ᵐ z∂μ,Integrable (fun y=>K (z,y)*β y) ν)
    (hC:∀y∈S,(∫⁻ z,ENNReal.ofReal |K (z,y)-K (z,z₀)| ∂μ)≤C):
    (∫⁻ z,ENNReal.ofReal |∫ y,K (z,y)*β y ∂ν| ∂μ)≤
      C*ENNReal.ofReal (∫ y,|β y| ∂ν) := by
  let T:Z×Y→ℝ:=fun q=>K q-K (q.1,z₀)
  have hT:Measurable T:=hK.sub (hK.comp (measurable_fst.prod_mk measurable_const))
  have H:=signed_density_L1 ν μ hT hm hβ hS hs hC
  refine (le_of_eq (lintegral_congr_ae ?_)).trans H
  filter_upwards [hI] with z hz
  have he:(∫ y,T (z,y)*β y ∂ν)=∫ y,K (z,y)*β y ∂ν:=by
    unfold T
    simp_rw [sub_mul]
    rw [integral_sub hz (hβ.const_mul _),integral_const_mul,h0,mul_zero,sub_zero]
  rw [he]

end
end R17
