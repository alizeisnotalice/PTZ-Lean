import R363.ActualOccupationLimits
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

lemma avgFun_pair_continuous {d:ℕ} (C:BoxChain d):
    Continuous (fun z:ℝ×(Fin d→ℝ)=>avgFun C z.1 z.2):=by
  unfold avgFun
  apply continuous_finset_prod
  intro i _
  let r:ℝ×(Fin d→ℝ)→ℝ:=C.r i ∘ Prod.fst
  let x:ℝ×(Fin d→ℝ)→ℝ:=(fun y=>y i) ∘ Prod.snd
  have hr:Continuous r:=(C.hr_cont i).comp continuous_fst
  have hx:Continuous x:=(continuous_apply i).comp continuous_snd
  change Continuous (fun z=>hFun (C.s i) (r z) (x z))
  unfold hFun overlapLen
  exact (continuous_const.max ((continuous_const.min (hx.add hr)).sub (continuous_const.max (hx.sub hr)))).div
    (continuous_const.mul hr) (fun z=>mul_ne_zero (by norm_num) (C.hr_pos i z.1).ne')

lemma negLogAvg_pair_measurable {d:ℕ} (C:BoxChain d):
    Measurable (fun z:ℝ×(Fin d→ℝ)=>negLogAvg C z.1 z.2):=
  (avgFun_pair_continuous C).measurable.log.neg

lemma BFun_pair_measurable {d:ℕ} (C:BoxChain d) (i:Fin d):
    Measurable (fun z:ℝ×(Fin d→ℝ)=>BFun (C.s i) (C.r i z.1) (z.2 i)):=by
  unfold BFun isSloping
  let r:ℝ×(Fin d→ℝ)→ℝ:=C.r i ∘ Prod.fst
  let x:ℝ×(Fin d→ℝ)→ℝ:=(fun y=>y i) ∘ Prod.snd
  have hr:Measurable r:=(C.hr_cont i).measurable.comp measurable_fst
  have hx:Measurable x:=(measurable_pi_apply i).comp measurable_snd
  exact measurable_const.piecewise ((measurableSet_lt (measurable_const.sub hr).abs hx.abs).inter
      (measurableSet_lt hx.abs (measurable_const.add hr))) measurable_const

lemma sigma_measurable {d:ℕ} (C:BoxChain d) (i:Fin d):Measurable (sigma C i):=by
  unfold sigma
  exact measurable_const.piecewise (measurableSet_lt (C.hr_cont i).measurable measurable_const) measurable_const
lemma kRate_measurable {d:ℕ} (C:BoxChain d):Measurable (kRate C):=by
  unfold kRate
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.piecewise (measurableSet_lt (C.hr_cont i).measurable measurable_const) (C.ha_meas i)

lemma VFun_pair_measurable {d:ℕ} (C:BoxChain d):
    Measurable (fun z:ℝ×(Fin d→ℝ)=>VFun C z.1 z.2):=by
  unfold VFun
  exact ((kRate_measurable C).comp measurable_fst).add (measurable_const.mul
    (Finset.measurable_sum _ (fun i _=>(((sigma_measurable C i).comp measurable_fst).mul ((C.ha_meas i).comp measurable_fst)).mul
      (BFun_pair_measurable C i))))

def occDensity {d:ℕ} (C:BoxChain d) (z:ℝ×(Fin d→ℝ)):ℝ:=VFun C z.1 z.2*(avgFun C z.1 z.2/boxVol C)
def occupationMeasure {d:ℕ} (C:ActualBoxChain d):Measure ℝ:=
  Measure.map (fun z:ℝ×(Fin d→ℝ)=>negLogAvg C.toChain z.1 z.2)
    ((volume.prod volume).withDensity (fun z=>ENNReal.ofReal (occDensity C.toChain z)))

lemma occDensity_nonneg {d:ℕ} (C:BoxChain d) (z:ℝ×(Fin d→ℝ)):0≤occDensity C z:=
  mul_nonneg (VFun_nonneg C z.1 z.2) (div_nonneg (avgFun_nonneg C z.1 z.2) (boxVol_pos C).le)
lemma occDensity_measurable {d:ℕ} (C:BoxChain d):Measurable (occDensity C):=
  (VFun_pair_measurable C).mul ((avgFun_pair_continuous C).measurable.div_const _)

theorem occupationMeasure_lintegral {d:ℕ} (C:ActualBoxChain d) {g:ℝ→ℝ≥0∞} (hg:Measurable g):
    ∫⁻ t,g t ∂occupationMeasure C=
      ∫⁻ l:ℝ,∫⁻ x:Fin d→ℝ,g (negLogAvg C.toChain l x)*ENNReal.ofReal (VFun C.toChain l x) ∂physicalMeasure C.toChain l:=by
  let B:=C.toChain
  have hD:Measurable (fun z:ℝ×(Fin d→ℝ)=>ENNReal.ofReal (occDensity B z)):=(occDensity_measurable B).ennreal_ofReal
  have hT:Measurable (fun z:ℝ×(Fin d→ℝ)=>negLogAvg B z.1 z.2):=negLogAvg_pair_measurable B
  unfold occupationMeasure
  rw [lintegral_map hg hT]
  let F:ℝ×(Fin d→ℝ)→ℝ≥0∞:=g ∘ (fun z=>negLogAvg B z.1 z.2)
  have hF0:Measurable F:=hg.comp hT
  change (∫⁻ z,F z ∂(volume.prod volume).withDensity (fun z=>ENNReal.ofReal (occDensity B z)))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF0]
  change (∫⁻ z,ENNReal.ofReal (occDensity B z)*F z ∂volume.prod volume)=_
  rw [lintegral_prod _ (hD.mul hF0).aemeasurable]
  apply lintegral_congr
  intro l
  have hA:Measurable (fun x=>ENNReal.ofReal (avgFun B l x/boxVol B)):=
    (((avgFun_pair_continuous B).comp (continuous_const.prodMk continuous_id)).measurable.div_const _).ennreal_ofReal
  have hF:Measurable (fun x=>g (negLogAvg B l x)*ENNReal.ofReal (VFun B l x)):=
    (hg.comp (negLogAvg_measurable B l)).mul (VFun_spatial_measurable B l).ennreal_ofReal
  unfold physicalMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hA hF]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (occDensity B (l,x))*g (negLogAvg B l x)=ENNReal.ofReal (avgFun B l x/boxVol B)*(g (negLogAvg B l x)*ENNReal.ofReal (VFun B l x))
  rw [occDensity,ENNReal.ofReal_mul (VFun_nonneg B l x)]
  ac_rfl

lemma VFun_le_sum_rates {d:ℕ} (C:BoxChain d) (l:ℝ) (x:Fin d→ℝ):VFun C l x≤∑ i,C.a i l:=by
  rw [VFun_eq_sum_VCoord]
  apply sum_le_sum
  intro i _
  unfold VCoord
  have h0:=BFun_nonneg (C.s i) (C.r i l) (x i)
  have h1:=BFun_le_one (C.s i) (C.r i l) (x i)
  split_ifs
  · have h:=mul_le_mul_of_nonneg_left h1 (C.ha_nonneg i l)
    linarith [C.ha_nonneg i l]
  · calc _≤C.a i l*1:=mul_le_mul_of_nonneg_left (by linarith) (C.ha_nonneg i l)
      _=_:=mul_one _

lemma occupationRate_integrable_spatial {d:ℕ} (C:ActualBoxChain d) {g:ℝ→ℝ} (hg:Continuous g)
    {M:ℝ} (hM:∀ u,‖g u‖≤M) (l:ℝ):
    Integrable (fun x=>VFun C.toChain l x*g (negLogAvg C.toChain l x)) (physicalMeasure C.toChain l):=by
  let B:=C.toChain
  letI:=physicalMeasure_prob B l
  apply boundedMeasurable_integrable ((VFun_spatial_measurable B l).mul (hg.measurable.comp (negLogAvg_measurable B l)))
    (K:=(∑ i,B.a i l)*M) (mul_nonneg (sum_nonneg fun i _=>B.ha_nonneg i l) ((norm_nonneg _).trans (hM 0)))
  intro x
  rw [abs_mul,abs_of_nonneg (VFun_nonneg B l x)]
  exact mul_le_mul (VFun_le_sum_rates B l x) (hM _) (abs_nonneg _) (sum_nonneg fun i _=>B.ha_nonneg i l)

theorem occupationMeasure_test {d:ℕ} (C:ActualBoxChain d) {g:ℝ→ℝ}
    (hg:Continuous g) (hc:HasCompactSupport g) (h0:∀ x,0≤g x):
    ∫⁻ t,ENNReal.ofReal (g t) ∂occupationMeasure C=
      ∫⁻ l,ENNReal.ofReal (occupationRate C g l):=by
  rw [occupationMeasure_lintegral C hg.measurable.ennreal_ofReal]
  apply lintegral_congr
  intro l
  obtain ⟨M,hM⟩:=hg.bounded_above_of_compact_support hc
  rw [occupationRate,ofReal_integral_eq_lintegral_ofReal (occupationRate_integrable_spatial C hg hM l) (Eventually.of_forall fun x=>mul_nonneg (VFun_nonneg C.toChain l x) (h0 _))]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_mul (VFun_nonneg C.toChain l x),mul_comm]

theorem occupationMeasure_test_le {d:ℕ} (C:ActualBoxChain d) {g:ℝ→ℝ}
    (hg:Continuous g) (hc:HasCompactSupport g) (h0:∀ x,0≤g x):
    ∫⁻ t,ENNReal.ofReal (g t) ∂occupationMeasure C≤∫⁻ t in Ioi 0,ENNReal.ofReal (g t):=by
  rw [occupationMeasure_test C hg hc h0,←ofReal_integral_eq_lintegral_ofReal
    (hg.integrable_of_hasCompactSupport hc).integrableOn (Eventually.of_forall h0)]
  exact occupation_continuous_inequality C hg hc h0

theorem occupationMeasure_test_eq {d:ℕ} (C:ActualBoxChain d) (shrink:∀ i,Tendsto (C.r i) atBot (𝓝 0))
    {g:ℝ→ℝ} (hg:Continuous g) (hc:HasCompactSupport g) (h0:∀ x,0≤g x):
    ∫⁻ t,ENNReal.ofReal (g t) ∂occupationMeasure C=∫⁻ t in Ioi 0,ENNReal.ofReal (g t):=by
  rw [occupationMeasure_test C hg hc h0,←ofReal_integral_eq_lintegral_ofReal
    (hg.integrable_of_hasCompactSupport hc).integrableOn (Eventually.of_forall h0)]
  exact occupation_continuous_equality C shrink hg hc h0

end
end R363
