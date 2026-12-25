import R17.MomentReceiver
import R17.PotentialRepresentation

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {Y Z:Type*} [MeasurableSpace Y] [MeasurableSpace Z]
variable (ν:Measure Y) (μ:Measure Z) [SFinite μ] [SFinite ν]

lemma densityAbs_finite {β:Y→ℝ} (hβ:Integrable β ν) :
    (∫⁻ y,ENNReal.ofReal |β y| ∂ν)<⊤ := by
  simpa only [←Real.norm_eq_abs,ofReal_norm_eq_enorm] using
    (hasFiniteIntegral_iff_enorm.1 hβ.hasFiniteIntegral)

lemma densityAbs_mass {β:Y→ℝ} (hβ:Integrable β ν) :
    (ν.withDensity (fun y=>ENNReal.ofReal |β y|)) univ=ENNReal.ofReal (∫ y,|β y| ∂ν) := by
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hβ.abs (Eventually.of_forall fun _=>abs_nonneg _)]

lemma densityAbs_ae_support {β:Y→ℝ} {S:Set Y} (hS:MeasurableSet S)
    (hs:Function.support β⊆S) :
    ∀ᵐ y ∂(ν.withDensity (fun y=>ENNReal.ofReal |β y|)),y∈S := by
  rw [ae_iff]
  change ν.withDensity (fun y=>ENNReal.ofReal |β y|) Sᶜ=0
  rw [withDensity_apply _ hS.compl]
  calc
    _ = ∫⁻_y:Y in Sᶜ,(0:ℝ≥0∞) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hS.compl] with y hy
      have hz:β y=0:=by by_contra hne;exact hy (hs hne)
      simp [hz]
    _ = 0 := lintegral_zero

/-- Literal signed density kernel pairing. The finite positive variation
measure is constructed from the actual density, and the quantitative
moment receiver is proved by true Holder–Tonelli. -/
theorem signed_density_moment {K:Z×Y→ℝ} (hK:Measurable K)
    {β:Y→ℝ} (hm:Measurable β) (hβ:Integrable β ν)
    {S:Set Y} (hS:MeasurableSet S) (hs:Function.support β⊆S)
    {p:ℝ} (hp:1<p) {C:ℝ≥0∞}
    (hC:∀y∈S,(∫⁻ z,ENNReal.ofReal (|K (z,y)|^p) ∂μ)≤C) :
    (∫⁻ z,ENNReal.ofReal (|∫ y,K (z,y)*β y ∂ν|^p) ∂μ)≤
      C*(ENNReal.ofReal (∫ y,|β y| ∂ν))^p := by
  let η:=ν.withDensity (fun y=>ENNReal.ofReal |β y|)
  letI : IsFiniteMeasure η:=isFiniteMeasure_withDensity (densityAbs_finite ν hβ).ne
  let F:Z×Y→ℝ≥0∞:=fun q=>ENNReal.ofReal |K q|
  have hF:Measurable F:=hK.abs.ennreal_ofReal
  have hp0:0<p:=(by norm_num:(0:ℝ)<1).trans hp
  have hC':∀ᵐ y∂η,(∫⁻ z,(F (z,y))^p ∂μ)≤C:=by
    filter_upwards [densityAbs_ae_support ν hS hs] with y hy
    simpa only [F,←ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le] using hC y hy
  have H:=kernel_moment_receiver μ η hF hp C hC'
  rw [densityAbs_mass ν hβ] at H
  refine (lintegral_mono (fun z=>?_)).trans H
  rw [←ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  apply ENNReal.rpow_le_rpow _ hp0.le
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

/-- Real zero-mass subtraction inside an actual kernel pairing. The
integrability is verified independently before using cancellation. -/
theorem signed_density_moment_cancel {K:Z×Y→ℝ} (hK:Measurable K)
    {β:Y→ℝ} (hm:Measurable β) (hβ:Integrable β ν)
    (h0:∫ y,β y ∂ν=0) {S:Set Y} (hS:MeasurableSet S) (hs:Function.support β⊆S)
    {p:ℝ} (hp:1<p) {C:ℝ≥0∞} (z₀:Y)
    (hI:∀ᵐ z∂μ,Integrable (fun y=>K (z,y)*β y) ν)
    (hC:∀y∈S,(∫⁻ z,ENNReal.ofReal (|K (z,y)-K (z,z₀)|^p) ∂μ)≤C) :
    (∫⁻ z,ENNReal.ofReal (|∫ y,K (z,y)*β y ∂ν|^p) ∂μ)≤
      C*(ENNReal.ofReal (∫ y,|β y| ∂ν))^p := by
  let T:Z×Y→ℝ:=fun q=>K q-K (q.1,z₀)
  have hT:Measurable T:=hK.sub (hK.comp (measurable_fst.prod_mk measurable_const))
  have H:=signed_density_moment ν μ hT hm hβ hS hs hp hC
  refine (le_of_eq (lintegral_congr_ae ?_)).trans H
  filter_upwards [hI] with z hz
  have he:(∫ y,T (z,y)*β y ∂ν)=∫ y,K (z,y)*β y ∂ν:=by
    unfold T
    simp_rw [sub_mul]
    rw [integral_sub hz (hβ.const_mul _),integral_const_mul,h0,mul_zero,sub_zero]
  rw [he]

end
end R17
