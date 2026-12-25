import R136.ActualDetachmentAE
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

def actualPreciseRep {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d):ℝ:=
  (limsup (fun k:ℕ=>(ballAvg u x (dyadicRadius k):EReal)) atTop).toReal

lemma actualPreciseRep_measurable {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    Measurable (actualPreciseRep u):=by
  unfold actualPreciseRep
  exact measurable_ereal_toReal.comp (Measurable.limsup fun k=>continuous_coe_real_ereal.measurable.comp
    (ballAvg_continuous hu (dyadicRadius_pos k)).measurable)

lemma strongApprox_ballAvg_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x:BVSpace d) (L:ℝ) {r:ℝ} (hr:0< r):ENNReal.ofReal |ballAvg u x r-L|   ≤  
      posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r:=by
  have H:=ballAvg_sub_abs_le (localIntegrable_ball hu x r) (integrableOn_const (hs:=measure_ball_lt_top.ne) (hC:=by simp)) (g₂:=fun _=>L)
  rw [ballAvg_const L x hr] at H
  have hI:Integrable (fun y=>|u y-L|) (volume.restrict (ball x r)):=
    ((localIntegrable_ball hu x r).sub (integrableOn_const (hs:=measure_ball_lt_top.ne) (hC:=by simp))).norm
  have hV:0<(volume (ball x r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)]
  rfl

lemma dyadicRadius_tends_pos:Tendsto dyadicRadius atTop (𝓝[>] 0):=
  tendsto_nhdsWithin_iff.mpr ⟨dyadicRadius_tends,Eventually.of_forall dyadicRadius_pos⟩

lemma strongApproxValue_eq_preciseRep {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (x:BVSpace d) {L:ℝ} (hL:strongApproxValue u x L):actualPreciseRep u x=L:=by
  have H: Tendsto (fun k=>ENNReal.ofReal |ballAvg u x (dyadicRadius k)-L|) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL.comp dyadicRadius_tends_pos)
      (fun _=>zero_le _) (fun k=>strongApprox_ballAvg_error hu.locallyIntegrable x L (dyadicRadius_pos k))
  have H':Tendsto (fun k=>|ballAvg u x (dyadicRadius k)-L|) atTop (𝓝 0):=by
    have HH:=(ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H
    change Tendsto (fun k=>(ENNReal.ofReal |ballAvg u x (dyadicRadius k)-L|).toReal) atTop (𝓝 (ENNReal.toReal 0)) at HH
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_zero] using HH
  have HL:Tendsto (fun k=>ballAvg u x (dyadicRadius k)) atTop (𝓝 L):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using H'
  unfold actualPreciseRep
  have Hlim:limsup (fun k:ℕ=>(ballAvg u x (dyadicRadius k):EReal)) atTop=(L:EReal):=(continuous_coe_real_ereal.continuousAt.tendsto.comp HL).limsup_eq
  rw [Hlim,EReal.toReal_coe]

lemma dyadicRadius_succ (n:ℕ):dyadicRadius (n+1)=dyadicRadius n/2:=by unfold dyadicRadius;rw [pow_succ,div_eq_mul_inv]
lemma dyadicRadius_antitone:Antitone dyadicRadius:=fun n m h=>pow_right_anti₀ (by norm_num:0 ≤ (2:ℝ)⁻¹) (by norm_num:(2:ℝ)⁻¹ ≤ 1) h

lemma exists_dyadic_majorant {r:ℝ} (hr:0< r) {N:ℕ} (hN:r<dyadicRadius N):
    ∃ k≥N,r  ≤  dyadicRadius k ∧ dyadicRadius k  ≤  2*r:=by
  have H:∃ n:ℕ,dyadicRadius n< r:=(dyadicRadius_tends.eventually (Iio_mem_nhds hr)).exists
  let n:=Nat.find H
  have hn:dyadicRadius n< r:=Nat.find_spec H
  have hNn:N<n:=by
    by_contra! h
    exact (hn.trans hN).not_le (dyadicRadius_antitone h)
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  have hkN:N  ≤  k:=by omega
  have hk':r  ≤  dyadicRadius k:=le_of_not_gt (Nat.find_min H (by omega:k<n))
  refine ⟨k,hkN,hk',?_⟩
  rw [hk,dyadicRadius_succ] at hn
  linarith

lemma posBallAvg_compare_factor {d:ℕ} [Nonempty (Fin d)] (f:BVSpace d→ℝ≥0∞) (x:BVSpace d)
    {r s:ℝ} (hr:0< r) (hrs:r  ≤  s) (hs:s  ≤  2*r):
    posBallAvg f x r   ≤   (2:ℝ≥0∞)^d*posBallAvg f x s:=by
  have hs0:0< s:=hr.trans_le hrs
  let Vr:=volume (ball x r)
  let Vs:=volume (ball x s)
  have hVr0:Vr≠0:=(measure_ball_pos volume _ hr).ne'
  have hVrt:Vr≠⊤:=measure_ball_lt_top.ne
  have hvol:Vs  ≤  (2:ℝ≥0∞)^d*Vr:=by
    unfold Vs Vr
    rw [volume_ball_scale x hs0,volume_ball_scale x hr]
    have H:ENNReal.ofReal (s^d)  ≤  (2:ℝ≥0∞)^d*ENNReal.ofReal (r^d):=by
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_pow (by norm_num:0  ≤  (2:ℝ)),←ENNReal.ofReal_mul (by positivity:0  ≤  (2:ℝ)^d),←mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs0.le hs _)
    exact (mul_le_mul_right' H _).trans_eq (by rw [mul_assoc])
  calc
    _ = (∫⁻ y in ball x r,f y)/Vr:=rfl
    _  ≤  (∫⁻ y in ball x s,f y)/Vr:=ENNReal.div_le_div_right (lintegral_mono' (Measure.restrict_mono (ball_subset_ball hrs) (le_refl _)) (le_refl _)) _
    _=posBallAvg f x s*Vs/Vr:=by rw [posAvg_mul_vol f x hs0]
    _  ≤  posBallAvg f x s*((2:ℝ≥0∞)^d*Vr)/Vr:=ENNReal.div_le_div_right (mul_le_mul_left' hvol _) _
    _=_:=by
      rw [ENNReal.div_eq_inv_mul]
      calc
        _=(Vr⁻¹*Vr)*((2:ℝ≥0∞)^d*posBallAvg f x s):=by ac_rfl
        _=_:=by rw [ENNReal.inv_mul_cancel hVr0 hVrt,one_mul]

lemma dyadicStrongApproxValue_iff {d:ℕ} [Nonempty (Fin d)] (u:BVSpace d→ℝ) (x:BVSpace d) (L:ℝ):
    strongApproxValue u x L ↔ Tendsto (fun k=>posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x (dyadicRadius k)) atTop (𝓝 0):=by
  constructor
  · intro H;exact H.comp dyadicRadius_tends_pos
  · intro H
    unfold strongApproxValue
    rw [tendsto_order]
    constructor
    · intro a ha;exact (not_lt_of_ge (zero_le a) ha).elim
    · intro a ha
      let f:=fun y=>ENNReal.ofReal |u y-L|
      have HT:Tendsto (fun k=>(2:ℝ≥0∞)^d*posBallAvg f x (dyadicRadius k)) atTop (𝓝 0):=by
        simpa only [mul_zero] using (ENNReal.continuous_const_mul (by simp:(2:ℝ≥0∞)^d≠⊤)).continuousAt.tendsto.comp H
      obtain ⟨N,hN⟩:=eventually_atTop.mp (HT.eventually (Iio_mem_nhds ha))
      filter_upwards [Ioo_mem_nhdsGT (dyadicRadius_pos N)] with r hr
      obtain ⟨k,hk,hrk,hkr⟩:=exists_dyadic_majorant hr.1 hr.2
      exact (posBallAvg_compare_factor f x hr.1 hrk hkr).trans_lt (hN k hk)

/-- Measurability of the full strong L¹ approximate continuity locus. -/
lemma measurableSet_strongApprox_locus {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    MeasurableSet {x:BVSpace d|strongApproxValue u x (actualPreciseRep u x)}:=by
  let L:=actualPreciseRep u
  have hL:Measurable L:=actualPreciseRep_measurable hu
  let g:=hu.aestronglyMeasurable.mk u
  have hg:Measurable g:=hu.aestronglyMeasurable.measurable_mk
  have hgeq:∀ᵐ x ∂volume,u x=g x:=hu.aestronglyMeasurable.ae_eq_mk
  let F:=fun k (x:BVSpace d)=>posBallAvg (fun y=>ENNReal.ofReal |g y-L x|) x (dyadicRadius k)
  have hF(k:ℕ):Measurable (F k):=by
    let s:=dyadicRadius k
    have hm:Measurable (fun z:BVSpace d×BVSpace d=>( {z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun z=>ENNReal.ofReal |g z.2-L z.1|) z):=
      (((hg.comp measurable_snd).sub (hL.comp measurable_fst)).abs.ennreal_ofReal).indicator (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
    have HI:Measurable (fun x:BVSpace d=>∫⁻ y in ball x s,ENNReal.ofReal |g y-L x|):=by
      convert hm.lintegral_prod_right' (ν:=volume) using 1
      funext x
      rw [←lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy:y∈ball x s
      · rw [indicator_of_mem hy,indicator_of_mem (show (x,y)∈{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
      · rw [indicator_of_notMem hy,indicator_of_notMem (show (x,y)∉{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
    change Measurable (fun x=> (∫⁻ y in ball x s,ENNReal.ofReal |g y-L x|)/volume (ball x s))
    have Hvol:(fun x:BVSpace d=>volume (ball x s))=fun _=>volume (ball (0:BVSpace d) s):=by
      funext x;rw [volume_ball_scale x (dyadicRadius_pos k),volume_ball_scale (0:BVSpace d) (dyadicRadius_pos k)]
    exact HI.div (Hvol.symm ▸ measurable_const)
  have hEq(x:BVSpace d) (k:ℕ):posBallAvg (fun y=>ENNReal.ofReal |u y-L x|) x (dyadicRadius k)=F k x:=by
    unfold F posBallAvg
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hgeq] with y hy
    rw [hy]
  have heq:{x:BVSpace d|strongApproxValue u x (L x)}={x|limsup (fun k=>F k x) atTop=0}:=by
    ext x
    rw [mem_setOf_eq,mem_setOf_eq,dyadicStrongApproxValue_iff]
    simp_rw [hEq]
    constructor
    · exact fun H=>H.limsup_eq
    · intro H
      rw [tendsto_order]
      exact ⟨fun a ha=>False.elim (not_lt_of_ge (zero_le a) ha),fun b hb=>((limsup_le_iff (u:=fun k=>F k x) (f:=atTop) (x:=0)).mp H.le) b hb⟩
  change MeasurableSet {x:BVSpace d|strongApproxValue u x (L x)}
  rw [heq]
  have Hm:Measurable (fun x=>limsup (fun k=>F k x) atTop):=Measurable.limsup hF
  have HE:{x:BVSpace d|limsup (fun k=>F k x) atTop=0}={x|limsup (fun k=>F k x) atTop ≤ 0}:=by
    ext x;exact eq_bot_iff
  rw [HE]
  exact measurableSet_le Hm measurable_const

end
end R136
