import R248.ActualCoordinateIBP
import Mathlib.MeasureTheory.Integral.Pi

/-! Actual normalized cube probability, product splitting and the bounded
integral interfaces used for the tensorized interval Poincare inequality. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

def intervalProb:Measure ℝ:=volume.withDensity (fun x=>ENNReal.ofReal (uniformInterval x))
def cubeProb (d:ℕ):Measure (R245.HeatSpace d):=volume.withDensity (fun x=>ENNReal.ofReal (cubeUniform x))

instance intervalProb_probability:IsProbabilityMeasure intervalProb:=by
  constructor
  rw [intervalProb,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal uniformInterval_integrable (Eventually.of_forall uniformInterval_nonneg),
      uniformInterval_mass,ENNReal.ofReal_one]

instance cubeProb_probability (d:ℕ):IsProbabilityMeasure (cubeProb d):=by
  constructor
  rw [cubeProb,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal (cubeUniform_integrable d) (Eventually.of_forall cubeUniform_nonneg),
      cubeUniform_mass,ENNReal.ofReal_one]

theorem intervalProb_eq:intervalProb=(1/2:ℝ≥0∞) • volume.restrict intervalI:=by
  unfold intervalProb uniformInterval
  have hf:(fun x:ℝ=>ENNReal.ofReal (intervalI.indicator (fun _=>(1/2:ℝ)) x))=
    intervalI.indicator (fun _=>(1/2:ℝ≥0∞)):=funext fun x=>by
      by_cases hx:x∈intervalI
      · simp [hx,one_div,ENNReal.ofReal_inv_of_pos (by norm_num : 0<(2:ℝ))]
      · simp [hx]
  rw [hf,withDensity_indicator (show MeasurableSet intervalI from measurableSet_Icc),withDensity_const]

theorem cubeProb_integral_eq {d:ℕ} (f:R245.HeatSpace d→ℝ):
    ∫ x,f x ∂cubeProb d=∫ x,cubeUniform x*f x:=by
  let H:R245.HeatSpace d→ℝ≥0:=fun x=>Real.toNNReal (cubeUniform x)
  have hH:Measurable H:=((cubeUniform_measurable d).real_toNNReal)
  have he:(fun x:R245.HeatSpace d=>ENNReal.ofReal (cubeUniform x))=(fun x=>(H x:ℝ≥0∞)):=funext fun x=>rfl
  rw [cubeProb,he,integral_withDensity_eq_integral_smul hH]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    change (↑(H x):ℝ)*f x=cubeUniform x*f x
    rw [show (↑(H x):ℝ)=cubeUniform x from Real.coe_toNNReal _ (cubeUniform_nonneg _)]

theorem cubeProb_split {n:ℕ} (i:Fin (n+1)):
    MeasurePreserving (splitCoord i) (cubeProb (n+1)) (intervalProb.prod (cubeProb n)):=by
  let E:=splitCoord i
  have hE:=splitCoord_preserving i
  refine ⟨E.measurable,?_⟩
  unfold cubeProb intervalProb
  rw [prod_withDensity (uniformInterval_measurable.ennreal_ofReal) ((cubeUniform_measurable n).ennreal_ofReal)]
  ext s hs
  rw [Measure.map_apply E.measurable hs,withDensity_apply _ (E.measurable hs),withDensity_apply _ hs,
    ←lintegral_indicator (E.measurable hs),←lintegral_indicator hs,
    ←hE.lintegral_comp_emb E.measurableEmbedding]
  apply lintegral_congr
  intro x
  by_cases hx:E x∈s
  · have hx':splitCoord i x∈s:=hx
    simp only [indicator_of_mem hx,indicator_of_mem hx',indicator_of_mem (show x∈E ⁻¹' s from hx)]
    have H:=cubeUniform_split i (E x).1 (E x).2
    change cubeUniform (E.symm (E x))=uniformInterval (E x).1*cubeUniform (E x).2 at H
    rw [MeasurableEquiv.symm_apply_apply] at H
    rw [H,ENNReal.ofReal_mul (uniformInterval_nonneg _)]
  · have hx':splitCoord i x∉s:=hx
    simp [hx,hx',show x∉E ⁻¹' s from hx]

theorem bounded_prob_integrable {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) {M:ℝ} (hM:0≤M) (hb:∀ x,|f x|≤M):Integrable f μ:=
  (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hb x)

theorem bounded_prob_mean_abs_le {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) {M:ℝ} (hM:0≤M) (hb:∀ x,|f x|≤M):|∫ x,f x ∂μ|≤M:=by
  rw [←Real.norm_eq_abs]
  calc
    _≤∫ x,‖f x‖ ∂μ:=norm_integral_le_integral_norm _
    _≤∫ _x,M ∂μ:=integral_mono (bounded_prob_integrable hf hM hb).norm (integrable_const _) (fun x=>by simpa only [Real.norm_eq_abs] using hb x)
    _=_:=by simp

theorem probability_Jensen_square {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) {M:ℝ} (hM:0≤M) (hb:∀ x,|f x|≤M):
    (∫ x,f x ∂μ)^2≤∫ x,f x^2 ∂μ:=by
  have hI:Integrable f μ:=bounded_prob_integrable hf hM hb
  have hI2:Integrable (fun x=>f x^2) μ:=bounded_prob_integrable (hf.pow_const (2:ℕ)) (sq_nonneg M)
    (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  have H:=weightedJensen_square (p:=fun _=>1) (μ:=μ) (f:=f) (fun _=>zero_le_one)
    (by simp) (integrable_const _) (by simpa only [one_mul] using hI) (by simpa only [one_mul] using hI2)
  simpa only [one_mul] using H

end
end R248.Actual
