import R248.ActualIntervalBoundary
import R245.ActualP2Complete

/-! Actual dimension-one Euclidean heat gradient energy, via the
measure-preserving single-coordinate product model already proved in R245. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

def oneCoord:MeasurableEquiv (R245.HeatSpace 1) ℝ:=
  MeasurableEquiv.funUnique (Fin 1) ℝ

theorem oneCoord_measurePreserving:MeasurePreserving oneCoord volume volume:=
  volume_preserving_funUnique (Fin 1) ℝ

theorem oneCoord_apply (y:R245.HeatSpace 1):oneCoord y=y 0:=by
  have h:default=(0:Fin 1):=Subsingleton.elim _ _
  change y default=y 0
  rw [h]

theorem oneCoord_symm_apply (x:ℝ) (j:Fin 1):oneCoord.symm x j=x:=rfl

def oneInput (q:ℝ→ℂ) (y:R245.HeatSpace 1):ℂ:=(intervalI.indicator q) (oneCoord y)

theorem oneInput_measurable {q:ℝ→ℂ} (hq:Measurable q):Measurable (oneInput q):=
  (hq.indicator measurableSet_Icc).comp oneCoord.measurable

theorem oneInput_integrable {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,‖q y‖≤M):
    Integrable (oneInput q):=by
  have hI:IntegrableOn q intervalI:=by
    letI:IsFiniteMeasure (volume.restrict intervalI:Measure ℝ):=⟨by
      rw [Measure.restrict_apply_univ,intervalI,volume_Icc];exact ENNReal.ofReal_lt_top⟩
    exact (integrable_const M).mono' hq.aestronglyMeasurable (Eventually.of_forall hbd)
  exact (oneCoord_measurePreserving.integrable_comp_emb oneCoord.measurableEmbedding).mpr
    (hI.integrable_indicator measurableSet_Icc)

theorem oneHeat1_eq (t x y:ℝ):R245.heat1 t x y=intervalPref t*rawGaussian t x y:=by
  unfold R245.heat1 intervalPref rawGaussian
  rw [one_div,show (y-x)^2=(x-y)^2 by ring]

theorem oneInput_gradient_eq (t x:ℝ) (q:ℝ→ℂ):
    R245.heatGrad t (oneInput q) 0 (oneCoord.symm x)=intervalHeatGrad t q x:=by
  unfold R245.heatGrad
  have he:(fun y:R245.HeatSpace 1=>((((y 0)-(oneCoord.symm x) 0)/(2*t))*R245.heatKernel 1 t (oneCoord.symm x) y:ℝ)*oneInput q y)=
      fun y:R245.HeatSpace 1=>(((((oneCoord y)-x)/(2*t))*R245.heat1 t x (oneCoord y):ℝ):ℂ)*(intervalI.indicator q) (oneCoord y):=by
    funext y
    simp only [R245.heatKernel,Fin.prod_univ_one,oneCoord_apply,oneCoord_symm_apply,oneInput]
  rw [he,oneCoord_measurePreserving.integral_comp oneCoord.measurableEmbedding (fun y:ℝ=>((((y-x)/(2*t))*R245.heat1 t x y:ℝ):ℂ)*(intervalI.indicator q) y)]
  unfold intervalHeatGrad
  rw [←integral_indicator (show MeasurableSet intervalI from measurableSet_Icc),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [oneHeat1_eq]
  by_cases hy:y∈intervalI
  · simp only [indicator_of_mem hy,Complex.ofReal_mul];ring
  · simp [indicator_of_notMem hy]

theorem oneInput_gradient_energy_eq (t x:ℝ) (q:ℝ→ℂ):
    R245.heatGradSq t (oneInput q) (oneCoord.symm x)=‖intervalHeatGrad t q x‖^2:=by
  rw [R245.heatGradSq,Fin.sum_univ_one,oneInput_gradient_eq]

set_option maxHeartbeats 1600000 in
theorem intervalGradSq_joint_measurable {q:ℝ→ℂ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ=>‖intervalHeatGrad p.1 q p.2‖^2):=by
  let F : ℝ×ℝ → ℝ×R245.HeatSpace 1:=fun p=>(p.1,oneCoord.symm p.2)
  let G : ℝ×R245.HeatSpace 1 → ℝ:=fun p=>R245.heatGradSq p.1 (oneInput q) p.2
  have hF:Measurable F:=measurable_fst.prodMk (oneCoord.symm.measurable.comp measurable_snd)
  have hG:Measurable G:=R245.heatGradSq_joint_measurable (oneInput_measurable hq)
  have he:G ∘ F = (fun p:ℝ×ℝ=>‖intervalHeatGrad p.1 q p.2‖^2):=funext fun p=>oneInput_gradient_energy_eq p.1 p.2 q
  rw [←he]
  exact hG.comp hF

def intervalInputEnergy (q:ℝ→ℂ):ℝ≥0∞:=∫⁻ y in intervalI,ENNReal.ofReal ‖q y‖^2

theorem oneInput_energy_eq (q:ℝ→ℂ):R245.complexInputEnergy 2 (oneInput q)=intervalInputEnergy q:=by
  unfold R245.complexInputEnergy intervalInputEnergy
  have H:(fun y:R245.HeatSpace 1=>‖oneInput q y‖ₑ^(2:ℝ))=
      fun y=>ENNReal.ofReal ‖(intervalI.indicator q) (oneCoord y)‖^2:=by
    funext y
    rw [oneInput,←ofReal_norm_eq_enorm,ENNReal.rpow_two]
  rw [H,oneCoord_measurePreserving.lintegral_comp_emb oneCoord.measurableEmbedding (fun y:ℝ=>ENNReal.ofReal ‖intervalI.indicator q y‖^2),←lintegral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  apply lintegral_congr
  intro y
  by_cases hy:y∈intervalI <;> simp [hy]

theorem true_interval_grad_energy {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,‖q y‖≤M):
    ∫⁻ t in Ioi 0,∫⁻ x:ℝ,ENNReal.ofReal (‖intervalHeatGrad t q x‖^2)≤
      (1/2:ℝ≥0∞)*intervalInputEnergy q:=by
  have H:=R245.heat_l2_upper_l1 (d:=1) 0 (by norm_num) (oneInput_integrable hq hM hbd) (oneInput_measurable hq)
  rw [R245.aperture_energy_equal 0 (by norm_num) (oneInput_measurable hq),oneInput_energy_eq] at H
  convert H using 1
  apply lintegral_congr
  intro t
  rw [←oneCoord_measurePreserving.symm.lintegral_comp_emb oneCoord.symm.measurableEmbedding (fun y=>ENNReal.ofReal (R245.heatGradSq t (oneInput q) y))]
  apply lintegral_congr
  intro x
  rw [oneInput_gradient_energy_eq]

end
end R248.Actual
