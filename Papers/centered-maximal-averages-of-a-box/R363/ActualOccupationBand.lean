import R363.ActualMeasureDomination
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

theorem actual_occupation_band {d:ℕ} (C:ActualBoxChain d):OccupationBandHyp C.toChain:=by
  constructor
  intro L h hh
  let B:=C.toChain
  let g:ℝ→ℝ≥0∞:=fun t=>(Ioo L (L+h)).indicator (fun t=>ENNReal.ofReal (Real.exp (t-L))) t
  have hg:Measurable g:=((Real.continuous_exp.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal).indicator measurableSet_Ioo
  have hB:=paper_occupation_actual C hg
  have hFull:(∫⁻ t in Ioi 0,g t)≤ENNReal.ofReal (Real.exp h-1):=by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    unfold g
    have hc:Continuous (fun t:ℝ=>Real.exp (t-L)):=Real.continuous_exp.comp (continuous_id.sub continuous_const)
    have hi:IntegrableOn (fun t:ℝ=>Real.exp (t-L)) (Ioo L (L+h)) volume:=hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [lintegral_indicator measurableSet_Ioo,←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun t=>(Real.exp_pos _).le),
      setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by linarith:L≤L+h),integral_band_exp]
  let F:ℝ×(Fin d→ℝ)→ℝ≥0∞:=fun z=>ENNReal.ofReal (if L<negLogAvg B z.1 z.2 ∧ negLogAvg B z.1 z.2<L+h ∧ 0<avgFun B z.1 z.2 then
    VFun B z.1 z.2*Real.exp (negLogAvg B z.1 z.2-L)*(avgFun B z.1 z.2/boxVol B) else 0)
  have hFM:Measurable F:=by
    unfold F
    apply Measurable.ennreal_ofReal
    apply Measurable.piecewise
    · exact ((measurableSet_lt measurable_const (negLogAvg_pair_measurable B)).inter
        ((measurableSet_lt (negLogAvg_pair_measurable B) measurable_const).inter
         (measurableSet_lt measurable_const (avgFun_pair_continuous B).measurable)))
    · exact ((VFun_pair_measurable B).mul ((negLogAvg_pair_measurable B).sub_const L).exp).mul
        ((avgFun_pair_continuous B).measurable.div_const _)
    · exact measurable_const
  have hE:(∫⁻ l:ℝ,∫⁻ x:Fin d→ℝ,F (l,x))=
      ∫⁻ l:ℝ,∫⁻ x:Fin d→ℝ,g (negLogAvg B l x)*ENNReal.ofReal (VFun B l x) ∂physicalMeasure B l:=by
    apply lintegral_congr
    intro l
    have hD:Measurable (fun x=>ENNReal.ofReal (avgFun B l x/boxVol B)):=
      (((avgFun_pair_continuous B).comp (continuous_const.prodMk continuous_id)).measurable.div_const _).ennreal_ofReal
    have hG:Measurable (fun x=>g (negLogAvg B l x)*ENNReal.ofReal (VFun B l x)):=
      (hg.comp (negLogAvg_measurable B l)).mul (VFun_spatial_measurable B l).ennreal_ofReal
    unfold physicalMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ hD hG]
    apply lintegral_congr
    intro x
    change F (l,x)=ENNReal.ofReal (avgFun B l x/boxVol B)*(g (negLogAvg B l x)*ENNReal.ofReal (VFun B l x))
    by_cases ht:negLogAvg B l x∈Ioo L (L+h)
    · have ht1:=ht.1
      have ht2:=ht.2
      by_cases hp:0<avgFun B l x
      · have hcond:L<negLogAvg B l x ∧ negLogAvg B l x<L+h ∧ 0<avgFun B l x:=⟨ht1,ht2,hp⟩
        simp only [F,g,indicator_of_mem ht,if_pos hcond]
        rw [ENNReal.ofReal_mul (mul_nonneg (VFun_nonneg B l x) (Real.exp_pos _).le),ENNReal.ofReal_mul (VFun_nonneg B l x)]
        ac_rfl
      · have hz:avgFun B l x=0:=le_antisymm (not_lt.mp hp) (avgFun_nonneg B l x)
        have hn:¬(L<negLogAvg B l x ∧ negLogAvg B l x<L+h ∧ 0<avgFun B l x):=fun H=>hp H.2.2
        simp [F,hn,hz]
    · have hn:¬(L<negLogAvg B l x ∧ negLogAvg B l x<L+h ∧ 0<avgFun B l x):=fun H=>ht ⟨H.1,H.2.1⟩
      simp [F,g,indicator_of_notMem ht,hn]
  change (∫⁻ x:Fin d→ℝ,∫⁻ l:ℝ,F (l,x))≤_
  rw [←lintegral_prod_symm' F hFM,lintegral_prod _ hFM.aemeasurable,hE]
  exact hB.trans hFull

end
end R363
