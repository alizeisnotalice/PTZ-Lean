import R324.ActualProbabilityShiftL2
import R324.FiniteAverageMoment
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000
lemma actual_probability_integral_power {Y:Type*}[MeasurableSpace Y](ν:Measure Y)[IsProbabilityMeasure ν]
    (g:Y→ℂ)(hg:Measurable g){p:ℝ}(hp:1≤p):
    ENNReal.ofReal (‖∫y,g y ∂ν‖^p)≤∫⁻y,ENNReal.ofReal (‖g y‖^p) ∂ν:=by
  let F:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal ‖g y‖
  have hN:ENNReal.ofReal ‖∫y,g y ∂ν‖≤∫⁻y,F y ∂ν:=by
    rw [ofReal_norm_eq_enorm]
    exact (enorm_integral_le_lintegral_enorm g).trans_eq (lintegral_congr fun y=>(ofReal_norm_eq_enorm _).symm)
  have hP:0≤p:=by linarith
  rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP]
  refine (ENNReal.rpow_le_rpow hN hP).trans ?_
  have h:=lintegral_prob_power_le ν F hg.norm.ennreal_ofReal hp
  simp_rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP]
  exact h
theorem actual_probability_translation_Lp {Y:Type*}[MeasurableSpace Y](ν:Measure Y)[IsProbabilityMeasure ν]
    (z:Y→Plane)(hz:Measurable z){f:Plane→ℂ}(hmf:Measurable f){p:ℝ}(hp:1≤p):
    (∫⁻x,ENNReal.ofReal (‖∫y,f (x-z y) ∂ν‖^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=by
  refine (lintegral_mono (fun x=>actual_probability_integral_power ν (fun y=>f (x-z y))
    (hmf.comp (measurable_const.sub hz)) hp)).trans ?_
  have hM:Measurable (fun z':Plane×Y=>ENNReal.ofReal (‖f (z'.1-z z'.2)‖^p)):=
    ((hmf.comp (measurable_fst.sub (hz.comp measurable_snd))).norm.pow_const p).ennreal_ofReal
  rw [←lintegral_prod _ hM.aemeasurable,lintegral_prod_symm _ hM.aemeasurable]
  have he:∀y:Y,(∫⁻x:Plane,ENNReal.ofReal (‖f (x-z y)‖^p))=∫⁻x:Plane,ENNReal.ofReal (‖f x‖^p):=by
    intro y
    have hMap:Measure.map (fun x:Plane=>x-z y) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure Plane)) (-z y)
    have h:=lintegral_map (μ:=volume) (hmf.norm.pow_const p).ennreal_ofReal (show Measurable (fun x:Plane=>x-z y) from measurable_id.sub_const _)
    rw [hMap] at h
    exact h.symm
  simp_rw [he]
  simp
theorem actual_inputMollified_Lp_contraction {f:Plane→ℂ}(hmf:Measurable f)(n:ℕ){p:ℝ}(hp:1≤p):
    (∫⁻x,ENNReal.ofReal (‖inputMollified f n x‖^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=by
  simp_rw [inputMollified_eq_prob]
  refine (actual_probability_translation_Lp (inputBumpMeasure n) id measurable_id (inputCutoff_measurable hmf n) hp).trans ?_
  apply lintegral_mono
  intro x
  unfold inputCutoff
  by_cases hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1) <;> simp [hx,Real.zero_rpow (by linarith:0<p).ne']
end
end R324
