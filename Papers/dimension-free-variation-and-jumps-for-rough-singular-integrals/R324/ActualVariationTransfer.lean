import R324.ActualDimFreeJumpTransfer
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {n N:ℕ}

/-- Literal actual planar finite-annulus variation estimate. Analytic
premise only; not an assumed proof of the paper. -/
def PlanarFiniteVariationAt (p q C:ℝ):Prop:=
  ∀(N:ℕ)(ε:Time N→ℝ)(R:ℝ),Monotone ε→(∀i,0<ε i∧ε i<R)→
  ∀(K:Circle→ℂ)(g:Vec 2→ℂ),Measurable K→Measurable g→(∫z,K z ∂circleProb)=0→
  (∃M:ℝ,∀x,‖g x‖≤M)→∀A:ℝ,0<A → orliczModular circleProb K A≤1→
    (∫⁻x,(finiteVariationPower (fun i=>planeAnnulus K g (ε i) R x) q)^(p/q) ∂volume)≤
      ENNReal.ofReal ((C*A)^p)*(∫⁻x,ENNReal.ofReal (‖g x‖^p) ∂volume)

lemma finiteVariationPower_smul {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (a:Time N→E){c q:ℝ}(hc:0≤c)(hq:0≤q):
    finiteVariationPower (fun i=>c•a i) q=ENNReal.ofReal (c^q)*finiteVariationPower a q:=by
  unfold finiteVariationPower
  simp_rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,Real.mul_rpow hc (norm_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hc _),←Finset.mul_sum]
  let F:Finset (Interval N)→ℝ≥0∞:=fun S=>∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^q)
  let C:=ENNReal.ofReal (c^q)
  have h:∀T:Finset (Finset (Interval N)),T.sup (fun S=>C*F S)=C*T.sup F:=by
    intro T
    induction T using Finset.induction_on with
    | empty=>simp
    | @insert S T hS ih=>
      rw [Finset.sup_insert,Finset.sup_insert,ih]
      rcases le_total (F S) (T.sup F) with h|h
      · rw [max_eq_right h,max_eq_right (mul_le_mul_left' h _)]
      · rw [max_eq_left h,max_eq_left (mul_le_mul_left' h _)]
  exact h _

/-- Actual probability tilt with a varying positive variation budget,
the direct Minkowski/Hölder analogue of the jump tilt. -/
theorem actual_weighted_finite_variation_average {X Y E:Type*}[MeasurableSpace X][MeasurableSpace Y]
    [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][MeasurableSpace E][BorelSpace E]
    [SecondCountableTopology E][MeasurableSub₂ E]
    (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][SigmaFinite ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    (w:Y→ℝ)(hw:Measurable w)(hwpos:∀y,0<w y)(H:ℝ)(hH:0<H)
    (hInt:∫⁻y,ENNReal.ofReal (w y) ∂ν=ENNReal.ofReal H)
    {r s:ℝ}(hr:1≤r)(hs:0<s)(hrs:1≤r*s)
    (hBound:∀ᵐy ∂ν,∫⁻x,(finiteVariationPower (a (y,x)) r)^s ∂μ≤ENNReal.ofReal ((w y)^(r*s))):
    (∫⁻x,(finiteVariationPower (fun i=>∫y,a (y,x) i ∂ν) r)^s ∂μ)≤ENNReal.ofReal (H^(r*s)):=by
  let f:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal (w y/H)
  have hf:Measurable f:=(hw.div_const H).ennreal_ofReal
  let ν':Measure Y:=ν.withDensity f
  have hFint:∫⁻y,f y ∂ν=1:=by
    unfold f
    simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul (le_of_lt (hwpos _)),lintegral_mul_const'' _ hw.ennreal_ofReal.aemeasurable]
    rw [hInt,←ENNReal.ofReal_mul hH.le]
    simp [mul_inv_cancel₀ hH.ne']
  haveI:IsProbabilityMeasure ν':=⟨by change ν.withDensity f Set.univ=1;rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hFint]⟩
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
  have hbJ:∀ᵐy ∂ν',∫⁻x,(finiteVariationPower (b (y,x)) r)^s ∂μ≤ENNReal.ofReal (H^(r*s)):=by
    filter_upwards [(withDensity_absolutelyContinuous ν f).ae_le hBound] with y hj
    change (∫⁻x,(finiteVariationPower (fun i=>(H/w y)•a (y,x) i) r)^s ∂μ)≤_
    simp_rw [finiteVariationPower_smul _ (div_nonneg hH.le (hwpos y).le) (zero_le_one.trans hr),
      ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    have hM:Measurable (fun x:X=>(finiteVariationPower (a (y,x)) r)^s):=
      (finiteVariationPower_measurable (fun x=>a (y,x)) (fun i=>(ha i).comp
        (measurable_const.prodMk measurable_id)) r).pow_const s
    rw [lintegral_const_mul _ hM]
    refine (mul_le_mul_left' hj _).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (div_nonneg hH.le (hwpos y).le) _) hs.le,
      ←Real.rpow_mul (div_nonneg hH.le (hwpos y).le),←ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hH.le (hwpos y).le) _),
      ←Real.mul_rpow (div_nonneg hH.le (hwpos y).le) (hwpos y).le]
    have he:H/w y*w y=H:=div_mul_cancel₀ H (hwpos y).ne'
    rw [he]
  have h:=finiteVariation_average_moment μ ν' b hb hbi hr hs hrs _ hbJ
  simpa only [hbInt] using h
end
end R324
