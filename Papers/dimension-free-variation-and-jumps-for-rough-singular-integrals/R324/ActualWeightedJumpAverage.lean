import R324.ActualFiniteJumpAverage
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

lemma finiteJumpCount_smul (a:Time N→E){c:ℝ}(hc:0<c)(u:ℝ):
    finiteJumpCount (fun i=>c•a i) u=finiteJumpCount a (u/c):=by
  unfold finiteJumpCount
  congr 1
  apply Finset.filter_congr
  intro S hS
  unfold FiniteJumpFamily
  simp_rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  constructor
  · intro h
    exact ⟨h.1,fun p hp=>(div_lt_iff₀ hc).2 (by simpa [mul_comm] using h.2 p hp)⟩
  · intro h
    exact ⟨h.1,fun p hp=>by simpa [mul_comm] using (div_lt_iff₀ hc).1 (h.2 p hp)⟩

/-- Actual varying frame jump budgets are averaged with no loss depending
on the number of frames. The measure is explicitly tilted by its positive
budget and the path scaled reciprocally; the physical average is identical. -/
theorem actual_weighted_finite_jump_average (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][SigmaFinite ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    (w:Y→ℝ)(hw:Measurable w)(hwpos:∀y,0<w y)(H:ℝ)(hH:0<H)
    (hInt:∫⁻y,ENNReal.ofReal (w y) ∂ν=ENNReal.ofReal H)
    {r s lam:ℝ}(hr:1≤r)(hr2:r<2)(hs:0<s)(hrs:1≤r*s)(hlam:0<lam)
    (hJump:∀ᵐ y ∂ν,∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (a (y,x)) u:ℝ≥0∞))≤
      ENNReal.ofReal ((w y/u)^(2*min 1 s))):
    positiveMoment μ s (fun x=>(finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((H/lam)^(2*min 1 s))*geometricJumpFactor r s:=by
  let f:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal (w y/H)
  have hf:Measurable f:=(hw.div_const H).ennreal_ofReal
  let ν':Measure Y:=ν.withDensity f
  have hFint:∫⁻y,f y ∂ν=1:=by
    unfold f
    simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul (le_of_lt (hwpos _)),lintegral_mul_const'' _ hw.ennreal_ofReal.aemeasurable]
    rw [hInt,←ENNReal.ofReal_mul hH.le]
    simp [mul_inv_cancel₀ hH.ne']
  haveI:IsProbabilityMeasure ν':=⟨by change ν.withDensity f Set.univ=1; rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hFint]⟩
  let b:Y×X→Time N→E:=fun z i=>(H/w z.1)•a z i
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>(measurable_const.div (hw.comp measurable_fst)).smul (ha i)
  have hscale:∀y x i,(f y).toReal•b (y,x) i=a (y,x) i:=by
    intro y x i
    change (ENNReal.ofReal (w y/H)).toReal•((H/w y)•a (y,x) i)=_
    rw [ENNReal.toReal_ofReal (div_nonneg (hwpos y).le hH.le),smul_smul]
    have he:w y/H*(H/w y)=1:=by field_simp [(hwpos y).ne',hH.ne']
    rw [he,one_smul]
  have hbi:∀x i,Integrable (fun y=>b (y,x) i) ν':=by
    intro x i
    apply (integrable_withDensity_iff_integrable_smul' hf (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).2
    simpa only [hscale] using hi x i
  have hbInt:∀x i,(∫y,b (y,x) i ∂ν')=(∫y,a (y,x) i ∂ν):=by
    intro x i
    rw [integral_withDensity_eq_integral_toReal_smul hf (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
    simp_rw [hscale]
  have hbJ:∀ᵐ y ∂ν',∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (b (y,x)) u:ℝ≥0∞))≤
      ENNReal.ofReal ((H/u)^(2*min 1 s)):=by
    filter_upwards [(withDensity_absolutelyContinuous ν f).ae_le hJump] with y hj
    intro u hu
    change positiveMoment μ s (fun x=>(finiteJumpCount (fun i=>(H/w y)•a (y,x) i) u:ℝ≥0∞))≤_
    simp_rw [finiteJumpCount_smul _ (div_pos hH (hwpos y))]
    have hh:=hj (u/(H/w y)) (div_pos hu (div_pos hH (hwpos y)))
    have he:w y/(u/(H/w y))=H/u:=by field_simp [(hwpos y).ne',hH.ne',hu.ne'] <;> ring
    simpa only [he] using hh
  have h:=actual_normalized_finite_jump_average μ ν' b hb hbi hr hr2 hs hrs hlam hH hbJ
  simpa only [hbInt] using h
end
end R324
