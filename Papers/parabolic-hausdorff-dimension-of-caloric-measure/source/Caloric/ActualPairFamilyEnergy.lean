import Caloric.ActualPairFamilyTransfer

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1600000
variable {W:Type*}[MeasurableSpace W]

/-- Exact old-data integrated energy of the actual split sibling
output. The right side uses the pure parent sum, not the sum of
child powers. This is the term entering source Proposition2. -/
theorem actual_pair_family_split_energy (μ:Measure W){θ:ℝ}
    (hθ0:0<θ)(hθ1:θ≤1/4){f g:W×ℝ→ℝ≥0∞}(hf:Measurable f)(hg:Measurable g):
    (∫⁻v,(pairFamilySplitDensity false f g v)^(1+θ)+
      (pairFamilySplitDensity true f g v)^(1+θ)∂μ.prod pairOutputReference)≤
      ENNReal.ofReal (1-literalPairGain θ*θ/27)*
        ∫⁻z,(f z+g z)^(1+θ)∂μ.prod (volume:Measure ℝ):=by
  letI:SFinite pairOutputReference:=by unfold pairOutputReference;infer_instance
  let A:W×PairOutput→ℝ≥0∞:=fun v=>(pairFamilySplitDensity false f g v)^(1+θ)+
    (pairFamilySplitDensity true f g v)^(1+θ)
  have hA:Measurable A:=((pairFamilySplitDensity_measurable false hf hg).pow_const _).add
    ((pairFamilySplitDensity_measurable true hf hg).pow_const _)
  let B:W×ℝ→ℝ≥0∞:=fun z=>(f z+g z)^(1+θ)
  have hB:Measurable B:=(hf.add hg).pow_const _
  let c:=ENNReal.ofReal (1-literalPairGain θ*θ/27)
  change (∫⁻v,A v∂μ.prod pairOutputReference)≤c*∫⁻z,B z∂μ.prod (volume:Measure ℝ)
  rw [lintegral_prod _ hA.aemeasurable,lintegral_prod _ hB.aemeasurable,
    ←lintegral_const_mul _ hB.lintegral_prod_right']
  apply lintegral_mono
  intro w
  let f':ℝ→ℝ≥0∞:=fun s=>f (w,s)
  let g':ℝ→ℝ≥0∞:=fun s=>g (w,s)
  have hf':Measurable f':=hf.comp (measurable_const.prodMk measurable_id)
  have hg':Measurable g':=hg.comp (measurable_const.prodMk measurable_id)
  change (∫⁻y,(pairFamilySplitDensity false f g (w,y))^(1+θ)+
    (pairFamilySplitDensity true f g (w,y))^(1+θ)∂pairOutputReference)≤
    ENNReal.ofReal (1-literalPairGain θ*θ/27)*(∫⁻s,(f' s+g' s)^(1+θ)∂volume)
  simpa only [pairFamilySplitDensity,pairFamilyPureDensity,pairSplitAction] using
    (actual_pair_split_energy hθ0 hθ1 hf' hg')

theorem actual_pair_family_split_norm (μ:Measure W){θ:ℝ}
    (hθ0:0<θ)(hθ1:θ≤1/4){f g:W×ℝ→ℝ≥0∞}(hf:Measurable f)(hg:Measurable g):
    (∫⁻v,(pairFamilySplitDensity false f g v)^(1+θ)+
      (pairFamilySplitDensity true f g v)^(1+θ)∂μ.prod pairOutputReference)^(1/(1+θ):ℝ)≤
      ENNReal.ofReal (literalPairFactor θ)*
        (∫⁻z,(f z+g z)^(1+θ)∂μ.prod (volume:Measure ℝ))^(1/(1+θ):ℝ):=by
  have hθ:0≤1/(1+θ):=by positivity
  have hE:=ENNReal.rpow_le_rpow (actual_pair_family_split_energy μ hθ0 hθ1 hf hg) hθ
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ,ENNReal.ofReal_rpow_of_nonneg
    (literalPairMoment_nonneg hθ0.le hθ1) hθ] at hE
  exact hE.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (literalPairFactor_root hθ0.le hθ1)) le_rfl)

end Caloric.Actual
