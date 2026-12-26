import R324.ActualPlanarRawMaxL2
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000

def familyMaxSq {I:Type*}[Fintype I](a:I→ℂ):ℝ≥0∞:=Finset.univ.sup (fun i=>ENNReal.ofReal (‖a i‖^2))
lemma familyMaxSq_ge {I:Type*}[Fintype I](a:I→ℂ)(i:I):ENNReal.ofReal (‖a i‖^2)≤familyMaxSq a:=
  Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^2)) (Finset.mem_univ _)
lemma familyMaxSq_le {I:Type*}[Fintype I](a:I→ℂ){B:ℝ≥0∞}(h:∀i,ENNReal.ofReal (‖a i‖^2)≤B):familyMaxSq a≤B:=
  Finset.sup_le (fun i _=>h i)
lemma familyMaxSq_measurable {I X:Type*}[Fintype I][MeasurableSpace X]
    (a:X→I→ℂ)(ha:∀i,Measurable (fun x=>a x i)):Measurable (fun x=>familyMaxSq (a x)):=by
  unfold familyMaxSq
  have h:∀S:Finset I,Measurable (fun x=>S.sup (fun i=>ENNReal.ofReal (‖a x i‖^2))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>
      simp_rw [Finset.sup_insert]
      exact ((ha i).norm.pow_const 2 |>.ennreal_ofReal).max ih
  exact h _
lemma familyMaxSq_smul {I:Type*}[Fintype I](a:I→ℂ){c:ℝ}(hc:0≤c):
    familyMaxSq (fun i=>c•a i)=ENNReal.ofReal (c^2)*familyMaxSq a:=by
  unfold familyMaxSq
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  let F:I→ℝ≥0∞:=fun i=>ENNReal.ofReal (‖a i‖^2)
  let C:=ENNReal.ofReal (c^2)
  have h:∀S:Finset I,S.sup (fun p=>C*F p)=C*S.sup F:=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simp
    | @insert p S hp ih=>
      rw [Finset.sup_insert,Finset.sup_insert,ih]
      rcases le_total (F p) (S.sup F) with h|h
      · rw [max_eq_right h,max_eq_right (mul_le_mul_left' h _)]
      · rw [max_eq_left h,max_eq_left (mul_le_mul_left' h _)]
  exact h _

/-- Actual weighted family maximal L² under Bochner averaging. Positive
cost tilt is identical to the jump theorem; probability Jensen and
genuine Fubini replace quasi-seminorm averaging. -/
theorem actual_weighted_family_max_average_L2 {X Y I:Type*}[Fintype I][MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][SigmaFinite ν]
    (a:Y×X→I→ℂ)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    (w:Y→ℝ)(hw:Measurable w)(hwpos:∀y,0<w y)(H:ℝ)(hH:0<H)
    (hInt:∫⁻y,ENNReal.ofReal (w y) ∂ν=ENNReal.ofReal H)
    (B:ℝ≥0∞)
    (hBound:∀ᵐy ∂ν,(∫⁻x,familyMaxSq (a (y,x)) ∂μ)≤ENNReal.ofReal ((w y)^2)*B):
    (∫⁻x,familyMaxSq (fun i=>∫y,a (y,x) i ∂ν) ∂μ)≤ENNReal.ofReal (H^2)*B:=by
  let f:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal (w y/H)
  have hf:Measurable f:=(hw.div_const H).ennreal_ofReal
  let ν':Measure Y:=ν.withDensity f
  have hFint:∫⁻y,f y ∂ν=1:=by
    unfold f
    simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul (le_of_lt (hwpos _)),lintegral_mul_const'' _ hw.ennreal_ofReal.aemeasurable]
    rw [hInt,←ENNReal.ofReal_mul hH.le]
    simp [mul_inv_cancel₀ hH.ne']
  haveI:IsProbabilityMeasure ν':=⟨by change ν.withDensity f Set.univ=1;rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hFint]⟩
  let b:Y×X→I→ℂ:=fun z i=>(H/w z.1)•a z i
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>(measurable_const.div (hw.comp measurable_fst)).smul (ha i)
  have hs:∀y x i,(f y).toReal•b (y,x) i=a (y,x) i:=by
    intro y x i
    change (ENNReal.ofReal (w y/H)).toReal•((H/w y)•a (y,x) i)=_
    rw [ENNReal.toReal_ofReal (div_nonneg (hwpos y).le hH.le),smul_smul]
    have he:w y/H*(H/w y)=1:=by field_simp [(hwpos y).ne',hH.ne']
    rw [he,one_smul]
  have hIntB:∀x i,(∫y,b (y,x) i ∂ν')=(∫y,a (y,x) i ∂ν):=by
    intro x i
    rw [integral_withDensity_eq_integral_toReal_smul hf (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
    simp_rw [hs]
  have hPt:∀x,familyMaxSq (fun i=>∫y,a (y,x) i ∂ν)≤∫⁻y,familyMaxSq (b (y,x)) ∂ν':=by
    intro x
    simp_rw [←hIntB]
    apply familyMaxSq_le
    intro i
    exact (actual_probability_integral_square ν' (fun y=>b (y,x) i) ((hb i).comp (measurable_id.prodMk measurable_const))).trans
      (lintegral_mono (fun y=>familyMaxSq_ge (b (y,x)) i))
  refine (lintegral_mono hPt).trans ?_
  have hmB:Measurable (fun z=>familyMaxSq (b z)):=familyMaxSq_measurable b hb
  rw [←lintegral_prod_symm _ hmB.aemeasurable,lintegral_prod _ hmB.aemeasurable]
  have hB':∀ᵐy ∂ν', (∫⁻x,familyMaxSq (b (y,x)) ∂μ)≤ENNReal.ofReal (H^2)*B:=by
    filter_upwards [(withDensity_absolutelyContinuous ν f).ae_le hBound] with y hy
    have he:∀x,familyMaxSq (b (y,x))=ENNReal.ofReal ((H/w y)^2)*familyMaxSq (a (y,x)):=
      fun x=>familyMaxSq_smul _ (div_nonneg hH.le (hwpos y).le)
    simp_rw [he]
    have hMe:Measurable (fun x:X=>familyMaxSq (a (y,x))):=(familyMaxSq_measurable a ha).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hMe]
    refine (mul_le_mul_left' hy _).trans_eq ?_
    rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    field_simp [(hwpos y).ne']
  exact (lintegral_mono_ae hB').trans_eq (by simp)
end
end R324
