import R245.ActualVarianceCore
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def heatGEn {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d):ℝ≥0∞ :=
    ENNReal.ofReal (heatG t f x)

def heatGradEn {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d):ℝ≥0∞ :=
    ENNReal.ofReal (heatGradSq t f x)

lemma heatGEn_measurable {d:ℕ} (t:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f):
    Measurable (heatGEn t f):=(heatG_measurable t hf).ennreal_ofReal

lemma heatGEn_eq {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d):
    heatGEn t f x=‖heatP t f x‖ₑ^(2:ℝ) := by
  unfold heatGEn heatG
  rw [ENNReal.rpow_two,←ofReal_norm_eq_enorm,ENNReal.ofReal_pow (norm_nonneg _)]

lemma heatPos_GEn_real {d:ℕ} (s t:ℝ) (hs:0≤s) (ht:0<t) {f:HeatSpace d→ℂ}
    (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d):
    heatPos s (heatGEn t f) x=ENNReal.ofReal (heatR s (heatG t f) x) := by
  obtain ⟨M,hM,hb⟩:=heatG_bounded_all ht (le_rfl:t≤t) hf
  exact heatPos_ofReal_nonneg s hs (heatG_measurable _ hfm) (fun y=>sq_nonneg _) M hM.le
    (fun y=>(hb t ⟨le_rfl,le_rfl⟩ y).1) x

lemma heatPos_gradEn_real {d:ℕ} (s t:ℝ) (hs:0≤s) (ht:0<t) {f:HeatSpace d→ℂ}
    (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d):
    heatPos s (heatGradEn t f) x=ENNReal.ofReal (heatR s (heatGradSq t f) x) := by
  have hh:=heatQReal_eq_actualQ (s/t) t (div_nonneg hs ht.le) ht hf hfm x
  unfold heatQReal actualQ at hh
  rw [div_mul_cancel₀ _ (ne_of_gt ht)] at hh
  exact hh.symm

lemma duhamelRate_integrable {d:ℕ} {T u v:ℝ} (hu:0<u) (huv:u≤v) (hv:v<T)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d):
    IntegrableOn (fun s=>heatDuhamelRate T s f x) (Ioc u v) := by
  have ht:0<T-v:=by linarith
  obtain ⟨M,hM,hb⟩:=heat_complex_bounded_all ht (show T-v≤T-u by linarith) hf
  have hconst:IntegrableOn (fun _:ℝ=>(d:ℝ)*M^2) (Ioc u v):=integrableOn_const (ne_of_lt measure_Ioc_lt_top)
  apply hconst.mono'
    ((heatDuhamelRate_joint_measurable T hfm).comp measurable_prodMk_right).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hts:T-s∈Icc (T-v) (T-u):=⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hbound (y:HeatSpace d):|heatGradSq (T-s) f y|≤(d:ℝ)*M^2:=by
    rw [abs_of_nonneg (heatGradSq_nonneg _ _ _)]
    unfold heatGradSq
    calc
      _ ≤ ∑ i:Fin d,M^2:=Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) ((hb _ hts y).2.2 i).1 _
      _ = _ := by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
  exact heatR_bounded s (hu.trans hs.1) (heatGradSq_measurable _ hfm) _ (by positivity) hbound x

lemma actualDuhamel_en {d:ℕ} {T u v:ℝ} (hu:0<u) (huv:u≤v) (hv:v<T)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) :
    heatPos v (heatGEn (T-v) f) x-heatPos u (heatGEn (T-u) f) x=
      2*(∫⁻ s in Ioc u v,heatPos s (heatGradEn (T-s) f) x) := by
  have htpv:0<T-v:=by linarith
  have htpu:0<T-u:=by linarith
  rw [heatPos_GEn_real v _ (hu.trans_le huv).le htpv hf hfm x,
    heatPos_GEn_real u _ hu.le htpu hf hfm x]
  have he:=actualDuhamel_interval hu huv hv hf hfm x
  change heatR v (heatG (T-v) f) x-heatR u (heatG (T-u) f) x=
    2*(∫ s in Ioc u v,heatDuhamelRate T s f x) at he
  have hun:0≤heatR u (heatG (T-u) f) x:=heatR_nonneg _ _ (fun _=>sq_nonneg _) _
  rw [←ENNReal.ofReal_sub _ hun,he,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
  rw [ofReal_integral_eq_lintegral_ofReal (duhamelRate_integrable hu huv hv hf hfm x)
    (Eventually.of_forall fun s=>heatDuhamelRate_nonneg T s f x)]
  rw [show ENNReal.ofReal (2:ℝ)=2 by norm_num]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (heatPos_gradEn_real s (T-s) (hu.trans hs.1).le (by linarith [hs.2]) hf hfm x).symm

lemma actualDuhamel_mono {d:ℕ} {T u v:ℝ} (hu:0<u) (huv:u≤v) (hv:v<T)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) :
    heatPos u (heatGEn (T-u) f) x≤heatPos v (heatGEn (T-v) f) x := by
  rw [heatPos_GEn_real _ _ hu.le (by linarith) hf hfm x,
    heatPos_GEn_real _ _ (hu.trans_le huv).le (by linarith) hf hfm x]
  apply ENNReal.ofReal_le_ofReal
  have hE:=actualDuhamel_interval hu huv hv hf hfm x
  have hn:0≤∫ s in Ioc u v,heatDuhamelRate T s f x:=integral_nonneg (fun s=>heatDuhamelRate_nonneg T s f x)
  change heatDuhamelCurve T u f x≤heatDuhamelCurve T v f x
  linarith

lemma heatPos_param_time_measurable {d:ℕ} (s:ℝ→ℝ) (hsm:Measurable s) {g:ℝ×HeatSpace d→ℝ≥0∞}
    (hg:Measurable g):
    Measurable (fun tx:ℝ×HeatSpace d=>heatPos (s tx.1) (fun y=>g (tx.1,y)) tx.2) := by
  unfold heatPos
  apply Measurable.ite (measurableSet_eq_fun (hsm.comp measurable_fst) measurable_const) hg
  have h1 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(s z.1.1,z.1.2,z.2)) :=
    (hsm.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact ((heatDensity_measurable.comp h1).mul (hg.comp h2)).lintegral_prod_right'

lemma heatPos_lintegral_commute {d:ℕ} (t:ℝ) (ht:0≤t) (μ:Measure ℝ) [SFinite μ]
    {G:ℝ×HeatSpace d→ℝ≥0∞} (hG:Measurable G) (x:HeatSpace d):
    heatPos t (fun y=>∫⁻ s,G (s,y) ∂μ) x=
      ∫⁻ s,heatPos t (fun y=>G (s,y)) x ∂μ := by
  by_cases hz:t=0
  · simp [hz,heatPos_zero]
  have htp:=lt_of_le_of_ne ht (Ne.symm hz)
  letI := heatProbability_isProbability t x htp
  have hGm : Measurable (fun y:HeatSpace d=>∫⁻ s,G (s,y) ∂μ):=
    (hG.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  rw [heatPos_prob_integral t htp hGm x]
  rw [lintegral_lintegral_swap (f:=fun y s=>G (s,y)) (hG.comp (measurable_snd.prodMk measurable_fst)).aemeasurable]
  apply lintegral_congr
  intro s
  exact (heatPos_prob_integral t htp (hG.comp (measurable_const.prodMk measurable_id)) x).symm

lemma heatPos_timeIntegral_compose {d:ℕ} (a δ v:ℝ) (ha:0<a) (hv:0≤v)
    {H:ℝ×HeatSpace d→ℝ≥0∞} (hH:Measurable H) (x:HeatSpace d):
    heatPos v (fun y=>2*(∫⁻ s in Ioc a (a+δ),heatPos s (fun z=>H (s,z)) y)) x=
      2*(∫⁻ s in Ioc a (a+δ),heatPos (v+s) (fun z=>H (s,z)) x):=by
  let G:ℝ×HeatSpace d→ℝ≥0∞:=fun sy=>heatPos sy.1 (fun z=>H (sy.1,z)) sy.2
  have hG:Measurable G:=heatPos_param_time_measurable (d:=d) id measurable_id hH
  have hM:Measurable (fun y:HeatSpace d=>∫⁻ s in Ioc a (a+δ),G (s,y)):=
    (hG.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  change heatPos v (fun y=>2*(∫⁻ s in Ioc a (a+δ),G (s,y))) x=_
  rw [heatPos_const_mul _ 2 hM,heatPos_lintegral_commute v hv _ hG]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  unfold G
  exact heatPos_semigroup _ _ hv (ha.trans hs.1).le (hH.comp (measurable_const.prodMk measurable_id)) x

lemma heatKernel_time_compare {d:ℕ} {a δ t s:ℝ} (ha:0<a) (hδ:0≤δ) (hat:a≤t) (hts:t≤s) (hs:s≤t+2*δ)
    (x y:HeatSpace d):
    (a/(a+2*δ))^((d:ℝ)/2)*heatKernel d t x y≤heatKernel d s x y := by
  have htp:=ha.trans_le hat
  have hsp:=htp.trans_le hts
  have hden:0<a+2*δ:=by linarith
  have hC:0≤a/(a+2*δ):=div_nonneg ha.le hden.le
  have hratio:a/(a+2*δ)≤t/s:=by
    rw [div_le_div_iff₀ hden hsp]
    nlinarith [mul_le_mul_of_nonneg_left hs ha.le,mul_le_mul_of_nonneg_right hat hδ]
  have hd:0≤(d:ℝ)/2:=by positivity
  have hr:=Real.rpow_le_rpow hC hratio hd
  have hπ:0<Real.pi:=Real.pi_pos
  have htpref:0<4*Real.pi*t:=by positivity
  have hspref:0<4*Real.pi*s:=by positivity
  have hpre:(t/s)^((d:ℝ)/2)*(4*Real.pi*t)^(-(d:ℝ)/2)=(4*Real.pi*s)^(-(d:ℝ)/2) := by
    have he:t/s=(4*Real.pi*t)/(4*Real.pi*s):=by field_simp;ring
    rw [he,Real.div_rpow htpref.le hspref.le,show -(d:ℝ)/2=-((d:ℝ)/2) by ring,Real.rpow_neg htpref.le,Real.rpow_neg hspref.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos htpref ((d:ℝ)/2)),ne_of_gt (Real.rpow_pos_of_pos hspref ((d:ℝ)/2))] <;> ring
  have hexp:Real.exp (-radiusSq (y-x)/(4*t))≤Real.exp (-radiusSq (y-x)/(4*s)):=by
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity:0<4*t) (by positivity:0<4*s)]
    nlinarith [mul_le_mul_of_nonpos_left hts (neg_nonpos.mpr (radiusSq_nonneg (y-x)))]
  rw [heatKernel_exp t x y htp,heatKernel_exp s x y hsp]
  calc
    _ ≤ (t/s)^((d:ℝ)/2)*((4*Real.pi*t)^(-(d:ℝ)/2)*Real.exp (-radiusSq (y-x)/(4*t))) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = (4*Real.pi*s)^(-(d:ℝ)/2)*Real.exp (-radiusSq (y-x)/(4*t)):=by rw [←mul_assoc,hpre]
    _ ≤ _ :=mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hspref.le _)

lemma heatPos_time_compare {d:ℕ} {a δ t s:ℝ} (ha:0<a) (hδ:0≤δ) (hat:a≤t) (hts:t≤s) (hs:s≤t+2*δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d):
    ENNReal.ofReal ((a/(a+2*δ))^((d:ℝ)/2))*heatPos t g x≤heatPos s g x := by
  have ht:=ha.trans_le hat
  have hsp:=ht.trans_le hts
  unfold heatPos
  simp only [if_neg (ne_of_gt ht),if_neg (ne_of_gt hsp)]
  change ENNReal.ofReal ((a/(a+2*δ))^((d:ℝ)/2))*(∫⁻ y,heatDensity t x y*g y)≤∫⁻ y,heatDensity s x y*g y
  rw [←lintegral_const_mul _ ((heatDensity_section_measurable t x).mul hg)]
  apply lintegral_mono
  intro y
  change ENNReal.ofReal ((a/(a+2*δ))^((d:ℝ)/2))*(ENNReal.ofReal (heatKernel d t x y)*g y)≤ENNReal.ofReal (heatKernel d s x y)*g y
  rw [←mul_assoc,←ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg ha.le (by linarith)) _)]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (heatKernel_time_compare ha hδ hat hts hs x y)) _

lemma lintegral_reflect_Ioc {G:ℝ→ℝ≥0∞} (hG:Measurable G) (T u v:ℝ):
    (∫⁻ s in Ioc u v,G (T-s))=∫⁻ t in Ioc (T-v) (T-u),G t := by
  have hp:MeasurePreserving (fun s:ℝ=>T-s) volume volume:=Measure.measurePreserving_sub_left volume T
  have he : (fun s:ℝ=>T-s) ⁻¹' Ico (T-v) (T-u)=Ioc u v := by
    ext s; simp only [Set.mem_preimage,Set.mem_Ico,Set.mem_Ioc]; constructor
    · intro h; exact ⟨by linarith [h.2],by linarith [h.1]⟩
    · intro h; exact ⟨by linarith [h.2],by linarith [h.1]⟩
  have hh:=hp.setLIntegral_comp_preimage (s:=Ico (T-v) (T-u)) measurableSet_Ico hG
  rw [he,restrict_Ico_eq_restrict_Ioc] at hh
  exact hh

end
end R245
#print axioms R245.actualDuhamel_en
#print axioms R245.heatPos_time_compare
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def smoothedHeatEnergy {d:ℕ} (a δ:ℝ) (f:HeatSpace d→ℂ) (j:ℕ) (x:HeatSpace d):ℝ≥0∞ :=
    heatPos a (heatGEn (a+(j:ℝ)*δ) f) x

lemma smoothedHeatEnergy_measurable {d:ℕ} (a δ:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) (j:ℕ):
    Measurable (smoothedHeatEnergy a δ f j):=heatPos_measurable _ (heatGEn_measurable _ hf)

lemma smoothedHeatEnergy_step {d:ℕ} (a δ:ℝ) (ha:0<a) (hδ:0≤δ)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (j:ℕ) (x:HeatSpace d):
    smoothedHeatEnergy a δ f (j+1) x≤heatPos δ (smoothedHeatEnergy a δ f j) x := by
  let T:=2*a+((j+1:ℕ):ℝ)*δ
  have hTv:T-(a+δ)=a+(j:ℝ)*δ:=by dsimp [T]; push_cast;ring
  have hTu:T-a=a+((j+1:ℕ):ℝ)*δ:=by dsimp [T];ring
  have hvt:a+δ<T:=by dsimp [T]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hδ]
  have H:=actualDuhamel_mono (T:=T) (u:=a) (v:=a+δ) ha (by linarith) hvt hf hfm x
  rw [hTv,hTu] at H
  unfold smoothedHeatEnergy
  rw [heatPos_semigroup δ a hδ ha.le (heatGEn_measurable _ hfm),add_comm δ a]
  exact H

lemma smoothedVariance_exact {d:ℕ} (a δ:ℝ) (ha:0<a) (hδ:0≤δ)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (j:ℕ) (x:HeatSpace d):
    energyVariance δ (smoothedHeatEnergy a δ f) j x =
      2*(∫⁻ s in Ioc a (a+δ),heatPos s (heatGradEn (2*a+((j+1:ℕ):ℝ)*δ-s) f) x) := by
  let T:=2*a+((j+1:ℕ):ℝ)*δ
  have hTv:T-(a+δ)=a+(j:ℝ)*δ:=by dsimp [T]; push_cast;ring
  have hTu:T-a=a+((j+1:ℕ):ℝ)*δ:=by dsimp [T];ring
  have hvt:a+δ<T:=by dsimp [T]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hδ]
  have H:=actualDuhamel_en (T:=T) (u:=a) (v:=a+δ) ha (by linarith) hvt hf hfm x
  rw [hTv,hTu] at H
  unfold energyVariance smoothedHeatEnergy
  rw [heatPos_semigroup δ a hδ ha.le (heatGEn_measurable _ hfm),add_comm δ a]
  exact H

lemma smoothedVariance_outer_exact {d:ℕ} (a δ:ℝ) (ha:0<a) (hδ:0≤δ)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (j:ℕ) (x:HeatSpace d):
    heatPos (((j+1:ℕ):ℝ)*δ) (energyVariance δ (smoothedHeatEnergy a δ f) j) x =
      2*(∫⁻ s in Ioc a (a+δ),heatPos (((j+1:ℕ):ℝ)*δ+s)
        (heatGradEn (2*a+((j+1:ℕ):ℝ)*δ-s) f) x) := by
  let T:=2*a+((j+1:ℕ):ℝ)*δ
  let H:ℝ×HeatSpace d→ℝ≥0∞:=fun sx=>heatGradEn (T-sx.1) f sx.2
  let G:ℝ×HeatSpace d→ℝ≥0∞:=fun sx=>ENNReal.ofReal (heatGradSq (T-sx.1) f sx.2)
  have hG : Measurable G := (heatGradSq_reflected_joint T hfm).ennreal_ofReal
  have heq:H=G:=rfl
  have hH:Measurable H:=heq.symm ▸ hG
  have he : energyVariance δ (smoothedHeatEnergy a δ f) j=
    (fun y=>2*(∫⁻ s in Ioc a (a+δ),heatPos s (fun z=>H (s,z)) y)):=
    funext (smoothedVariance_exact a δ ha hδ hf hfm j)
  rw [he]
  exact heatPos_timeIntegral_compose a δ _ ha (by positivity) hH x

def heatTimeFactor (d:ℕ) (a δ:ℝ):ℝ≥0∞:=ENNReal.ofReal ((a/(a+2*δ))^((d:ℝ)/2))

lemma smoothedVariance_outer_lower {d:ℕ} (a δ:ℝ) (ha:0<a) (hδ:0≤δ)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (j:ℕ) (x:HeatSpace d):
    2*heatTimeFactor d a δ*(∫⁻ t in Ioc (a+(j:ℝ)*δ) (a+((j+1:ℕ):ℝ)*δ),actualQ 1 t f x)≤
    heatPos (((j+1:ℕ):ℝ)*δ) (energyVariance δ (smoothedHeatEnergy a δ f) j) x := by
  let T:=2*a+((j+1:ℕ):ℝ)*δ
  have hTv:T-(a+δ)=a+(j:ℝ)*δ:=by dsimp [T]; push_cast;ring
  have hTu:T-a=a+((j+1:ℕ):ℝ)*δ:=by dsimp [T];ring
  have hQm : Measurable (fun t=>actualQ 1 t f x):=
    (actualQ_joint_measurable 1 hfm).comp measurable_prodMk_right
  have hr:=lintegral_reflect_Ioc hQm T a (a+δ)
  rw [hTv,hTu] at hr
  have hQref : Measurable (fun s:ℝ=>actualQ 1 (T-s) f x):=hQm.comp (measurable_const.sub measurable_id)
  rw [smoothedVariance_outer_exact a δ ha hδ hf hfm j,←hr,mul_assoc,
    ←lintegral_const_mul (μ:=volume.restrict (Ioc a (a+δ))) (heatTimeFactor d a δ) hQref]
  apply mul_le_mul_left'
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hat:a≤T-s:=by dsimp [T]; push_cast; nlinarith [hs.2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hδ]
  have hts:T-s≤((j+1:ℕ):ℝ)*δ+s:=by dsimp [T]; linarith [hs.1]
  have hst:((j+1:ℕ):ℝ)*δ+s≤T-s+2*δ:=by dsimp [T]; linarith [hs.2]
  simpa [actualQ,heatTimeFactor,heatGradEn,one_mul,T] using
    heatPos_time_compare ha hδ hat hts hst (heatGradSq_measurable _ hfm).ennreal_ofReal x

lemma smoothedHeatEnergy_initial_bound {d:ℕ} (a δ q:ℝ) (ha:0<a) (hq:1<q)
    {f:HeatSpace d→ℂ} (hfm:Measurable f):
    (∫⁻ x,smoothedHeatEnergy a δ f 0 x^q)≤complexInputEnergy (2*q) f := by
  unfold smoothedHeatEnergy complexInputEnergy
  simp only [Nat.cast_zero,zero_mul,add_zero]
  calc
    _ ≤ ∫⁻ x,heatPos a (fun y=>heatGEn a f y^q) x :=
      lintegral_mono (fun x=>heatPos_jensen a q ha.le hq (heatGEn_measurable a hfm) x)
    _ = ∫⁻ x,heatGEn a f x^q :=heatPos_preserves_mass a ha.le ((heatGEn_measurable _ hfm).pow_const q)
    _ ≤ ∫⁻ x,heatPos a (fun y=>‖f y‖ₑ^(2*q)) x := by
      apply lintegral_mono
      intro x
      change heatGEn a f x^q≤heatPos a (fun y=>‖f y‖ₑ^(2*q)) x
      rw [heatGEn_eq,←ENNReal.rpow_mul]
      apply (ENNReal.rpow_le_rpow (heatP_enorm_le a (f:=f) x) (by positivity:0≤2*q)).trans
      exact heatPos_jensen a (2*q) ha.le (by linarith) hfm.enorm x
    _ = _ :=heatPos_preserves_mass a ha.le (hfm.enorm.pow_const _)

end
end R245
#print axioms R245.smoothedVariance_outer_lower
#print axioms R245.smoothedHeatEnergy_initial_bound
