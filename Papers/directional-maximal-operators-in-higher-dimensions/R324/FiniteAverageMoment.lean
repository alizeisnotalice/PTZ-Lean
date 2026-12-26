import R324.FiniteAveragePower
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

lemma lintegral_prob_power_le (ν:Measure Y)[IsProbabilityMeasure ν]
    (f:Y→ℝ≥0∞)(hf:Measurable f){m:ℝ}(hm:1 ≤ m):
    (∫⁻y,f y ∂ν)^m ≤∫⁻y,f y^m ∂ν:=by
  rcases eq_or_lt_of_le hm with h|h
  · simp [←h]
  have h0:0 < m:=zero_lt_one.trans h
  have hpq:=Real.HolderConjugate.conjExponent h
  have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf.aemeasurable
    (g:=fun _=>1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,ENNReal.one_rpow] at hh
  have hR:=ENNReal.rpow_le_rpow hh h0.le
  rwa [←ENNReal.rpow_mul,one_div_mul_cancel h0.ne',ENNReal.rpow_one] at hR

/-- Probability averaging of actual r-variation powers in L^s, when
r*s≥1. Valid even for s<1 because Minkowski is first in ℓ^r, then
Hölder in the probability variable at exponent r*s. -/
theorem finiteVariation_average_moment (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][IsProbabilityMeasure ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    {r s:ℝ}(hr:1≤r)(hs:0<s)(hrs:1≤r*s)
    (B:ℝ≥0∞)(hB:∀ᵐy ∂ν,∫⁻x,(finiteVariationPower (a (y,x)) r)^s ∂μ ≤B):
    (∫⁻x,(finiteVariationPower (fun i=>∫y,a (y,x) i ∂ν) r)^s ∂μ)≤B:=by
  have hr0:0<r:=zero_lt_one.trans_le hr
  have hme:Measurable (fun z:Y×X=>finiteVariation (a z) r):=finiteVariation_measurable a ha r
  have hme2:Measurable (fun z:Y×X=>(finiteVariationPower (a z) r)^s):=
    (finiteVariationPower_measurable a ha r).pow_const s
  have hp:∀x,(finiteVariationPower (fun i=>∫y,a (y,x) i ∂ν) r)^s
      ≤∫⁻y,(finiteVariationPower (a (y,x)) r)^s ∂ν:=by
    intro x
    have H:=finiteVariation_average_le (μ:=ν) (fun y=>a (y,x)) 
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hr
    have hR:=ENNReal.rpow_le_rpow H (mul_pos hr0 hs).le
    rw [ENNReal.rpow_mul,finiteVariation_of_norm _ hr0] at hR
    refine hR.trans ?_
    have hv:=lintegral_prob_power_le ν (fun y=>finiteVariation (a (y,x)) r)
      (hme.comp (measurable_id.prodMk measurable_const)) hrs
    simpa only [ENNReal.rpow_mul,finiteVariation_of_norm _ hr0] using hv
  calc
    _≤∫⁻x,∫⁻y,(finiteVariationPower (a (y,x)) r)^s ∂ν ∂μ:=lintegral_mono hp
    _=∫⁻y,∫⁻x,(finiteVariationPower (a (y,x)) r)^s ∂μ ∂ν:=by
      rw [lintegral_lintegral_swap]
      exact hme2.comp measurable_swap |>.aemeasurable
    _≤∫⁻y,B ∂ν:=lintegral_mono_ae hB
    _=B:=by simp

lemma finiteJumpCount_perturb (a b:Time N→E){lam:ℝ}(hlam:0≤lam)
    (h:∀i,‖a i-b i‖≤lam):
    finiteJumpCount a (4*lam)≤finiteJumpCount b (2*lam):=by
  unfold finiteJumpCount
  apply Finset.sup_mono
  intro S hS
  have hJ:FiniteJumpFamily a (4*lam) S:=(Finset.mem_filter.mp hS).2
  refine Finset.mem_filter.mpr ⟨mem_allFamilies _,hJ.1,?_⟩
  intro p hp
  have hh:‖a p.2-a p.1‖≤‖a p.2-b p.2‖+‖b p.2-b p.1‖+‖b p.1-a p.1‖:=by
    have he:a p.2-a p.1=(a p.2-b p.2)+(b p.2-b p.1)+(b p.1-a p.1):=by abel
    conv_lhs=>rw [he]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  rw [norm_sub_rev (b p.1) (a p.1)] at hh
  linarith [hJ.2 p hp,h p.1,h p.2]

lemma greedyApprox_integrable (ν:Measure Y)[IsFiniteMeasure ν]
    (a:Y→Time N→E)(ha:∀i,Measurable (fun y=>a y i))(hi:∀i,Integrable (fun y=>a y i) ν)
    {lam:ℝ}(hlam:0≤lam)(i:Time N):
    Integrable (fun y=>greedyApprox (a y) lam i) ν:=by
  refine ((hi i).norm.add (integrable_const lam)).mono'
    ((greedyApprox_measurable a ha (fun _=>lam) measurable_const i).aestronglyMeasurable) ?_
  filter_upwards with y
  have he:greedyApprox (a y) lam i=a y i-(a y i-greedyApprox (a y) lam i):=by abel
  conv_lhs=>rw [he]
  exact (norm_sub_le _ _).trans (add_le_add_left (greedyApprox_error (a y) hlam i) _)

lemma greedy_average_error (ν:Measure Y)[IsProbabilityMeasure ν]
    (a:Y→Time N→E)(ha:∀i,Measurable (fun y=>a y i))(hi:∀i,Integrable (fun y=>a y i) ν)
    {lam:ℝ}(hlam:0≤lam)(i:Time N):
    ‖(∫y,a y i ∂ν)-(∫y,greedyApprox (a y) lam i ∂ν)‖≤lam:=by
  rw [←integral_sub (hi i) (greedyApprox_integrable ν a ha hi hlam i)]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _=>norm_nonneg _) (integrable_const lam)
      (Filter.Eventually.of_forall fun y=>greedyApprox_error (a y) hlam i)).trans (by simp))
end
end R324
