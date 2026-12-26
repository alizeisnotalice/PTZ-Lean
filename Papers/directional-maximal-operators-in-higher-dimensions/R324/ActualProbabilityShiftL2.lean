import R324.ActualMollifiedCompactApprox
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- Actual norm square Jensen bound on a probability, using ordinary
Bochner norm inequality and ENNReal Hölder. No finiteness on the
spatial L² input is needed in the resulting nonnegative inequality. -/
lemma actual_probability_integral_square {Y:Type*}[MeasurableSpace Y](ν:Measure Y)[IsProbabilityMeasure ν]
    (g:Y→ℂ)(hg:Measurable g):
    ENNReal.ofReal (‖∫y,g y ∂ν‖^2)≤∫⁻y,ENNReal.ofReal (‖g y‖^2) ∂ν:=by
  let F:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal ‖g y‖
  have hF:Measurable F:=hg.norm.ennreal_ofReal
  have hH:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hF.aemeasurable
    (measurable_const.aemeasurable:AEMeasurable (fun _:Y=>(1:ℝ≥0∞)) ν)
  simp only [mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,ENNReal.rpow_one] at hH
  change (∫⁻y,F y*1 ∂ν)≤_ at hH
  simp only [mul_one] at hH
  have hN:ENNReal.ofReal ‖∫y,g y ∂ν‖≤∫⁻y,F y ∂ν:=by
    rw [ofReal_norm_eq_enorm]
    exact (enorm_integral_le_lintegral_enorm g).trans_eq (lintegral_congr fun y=>(ofReal_norm_eq_enorm _).symm)
  have hS:=ENNReal.rpow_le_rpow (hN.trans hH) (show 0≤(2:ℝ) by norm_num)
  rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at hS
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] at hS
  simpa only [F,ENNReal.rpow_natCast] using hS

theorem actual_probability_translation_L2 {Y:Type*}[MeasurableSpace Y](ν:Measure Y)[IsProbabilityMeasure ν]
    (z:Y→Plane)(hz:Measurable z){f:Plane→ℂ}(hmf:Measurable f):
    (∫⁻x,ENNReal.ofReal (‖∫y,f (x-z y) ∂ν‖^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=by
  refine (lintegral_mono (fun x=>actual_probability_integral_square ν (fun y=>f (x-z y))
    (hmf.comp (measurable_const.sub hz)))).trans ?_
  have hM:Measurable (fun p:Plane×Y=>ENNReal.ofReal (‖f (p.1-z p.2)‖^2)):=
    ((hmf.comp (measurable_fst.sub (hz.comp measurable_snd))).norm.pow_const 2).ennreal_ofReal
  rw [←lintegral_prod _ hM.aemeasurable,lintegral_prod_symm _ hM.aemeasurable]
  have he:∀y:Y,(∫⁻x:Plane,ENNReal.ofReal (‖f (x-z y)‖^2))=∫⁻x:Plane,ENNReal.ofReal (‖f x‖^2):=by
    intro y
    have hMap:Measure.map (fun x:Plane=>x-z y) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure Plane)) (-z y)
    have h:=lintegral_map (μ:=volume) (hmf.norm.pow_const 2).ennreal_ofReal (show Measurable (fun x:Plane=>x-z y) from measurable_id.sub_const _)
    rw [hMap] at h
    exact h.symm
  simp_rw [he]
  simp
theorem actual_inputMollified_L2_contraction {f:Plane→ℂ}(hmf:Measurable f)(n:ℕ):
    (∫⁻x,ENNReal.ofReal (‖inputMollified f n x‖^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=by
  simp_rw [inputMollified_eq_prob]
  refine (actual_probability_translation_L2 (inputBumpMeasure n) id measurable_id (inputCutoff_measurable hmf n)).trans ?_
  apply lintegral_mono
  intro x
  unfold inputCutoff
  by_cases hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1) <;> simp [hx]
end
end R324
