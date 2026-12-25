import R248.ActualExteriorHardy
import R248.ActualIntervalNear
import R248.ActualIntervalEnergy

/-! Combine the true right/left exteriors, near region and all-time
unweighted heat energy. This is the manuscript's interval Hardy bound
for actual bounded measurable complex inputs. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem intervalInputEnergy_gShift (q:ℝ→ℂ):
    ∫⁻ z in Ioi 0,ENNReal.ofReal (gShift q z)^2=intervalInputEnergy q:=by
  have H:(fun z=>ENNReal.ofReal (gShift q z)^2)=
      (Icc (0:ℝ) 2).indicator (fun z=>ENNReal.ofReal ‖q (1-z)‖^2):=by
    funext z
    unfold gShift shiftedInput
    by_cases hz:z∈Icc (0:ℝ) 2 <;> simp [hz]
  rw [H,lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have he:Icc (0:ℝ) 2∩Ioi 0=Ioc 0 2:=by
    ext z;constructor
    · rintro ⟨h1,h2⟩;exact ⟨h2,h1.2⟩
    · rintro ⟨h1,h2⟩;exact ⟨⟨h1.le,h2⟩,h1⟩
  rw [he,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  unfold intervalInputEnergy
  rw [←lintegral_indicator measurableSet_Icc,←lintegral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  rw [←lintegral_sub_left_eq_self (intervalI.indicator (fun y=>ENNReal.ofReal ‖q y‖^2)) 1]
  apply lintegral_congr
  intro z
  have he:1-z∈intervalI↔z∈Icc (0:ℝ) 2:=by
    change (-1:ℝ)≤1-z ∧ 1-z≤1 ↔ 0≤z∧z≤2
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases h:z∈Icc (0:ℝ) 2
  · simp [h,he.mpr h]
  · simp [h,show 1-z∉intervalI from fun hz=>h (he.mp hz)]

theorem intervalInputEnergy_reflect (q:ℝ→ℂ):intervalInputEnergy (fun y=>q (-y))=intervalInputEnergy q:=by
  unfold intervalInputEnergy
  rw [←lintegral_indicator (show MeasurableSet intervalI from measurableSet_Icc),
    ←lintegral_indicator (show MeasurableSet intervalI from measurableSet_Icc)]
  rw [←lintegral_neg_eq_self (intervalI.indicator (fun y=>ENNReal.ofReal ‖q y‖^2))]
  apply lintegral_congr
  intro y
  have he:-y∈intervalI↔y∈intervalI:=by
    change -1≤ -y ∧ -y≤1 ↔ -1≤y ∧ y≤1
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases hy:y∈intervalI
  · simp [hy,he.mpr hy]
  · simp [hy,show -y∉intervalI from fun h=>hy (he.mp h)]

theorem intervalW_joint_measurable:
    Measurable (fun p:ℝ×ℝ=>intervalW p.1 p.2):=by
  have hm:Measurable (fun p:(ℝ×ℝ)×ℝ=>rawGaussian p.1.1 p.1.2 p.2):=by unfold rawGaussian;fun_prop
  have hpre:Measurable (fun p:ℝ×ℝ=>intervalPref p.1):=by unfold intervalPref;fun_prop
  have hi:Measurable (fun p:ℝ×ℝ=>∫ y in intervalI,rawGaussian p.1 p.2 y):=
    (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict intervalI)).measurable
  unfold intervalW postMoment
  simp only [pow_zero,one_mul]
  exact hpre.mul hi

def intervalHardyDensity (q:ℝ→ℂ) (t x:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (‖intervalHeatGrad t q x‖^2/intervalW t x)

theorem intervalHardyDensity_measurable {q:ℝ→ℂ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ=>intervalHardyDensity q p.1 p.2):=
  ((intervalGradSq_joint_measurable hq).div intervalW_joint_measurable).ennreal_ofReal

def rightRegionDensity (q:ℝ→ℂ) (t x:ℝ):ℝ≥0∞:=
  if t≤1 ∧ 1+Real.sqrt t≤x then intervalHardyDensity q t x else 0

def leftRegionDensity (q:ℝ→ℂ) (t x:ℝ):ℝ≥0∞:=
  if t≤1 ∧ x≤ -1-Real.sqrt t then intervalHardyDensity q t x else 0

def nearRegionDensity (q:ℝ→ℂ) (t x:ℝ):ℝ≥0∞:=
  if t≤1 ∧ -1-Real.sqrt t≤x ∧ x≤1+Real.sqrt t then intervalHardyDensity q t x else 0

theorem rightRegionDensity_measurable {q:ℝ→ℂ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ=>rightRegionDensity q p.1 p.2):=by
  unfold rightRegionDensity
  apply Measurable.ite _ (intervalHardyDensity_measurable hq) measurable_const
  exact (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le (measurable_const.add (Real.continuous_sqrt.measurable.comp measurable_fst)) measurable_snd)

theorem leftRegionDensity_measurable {q:ℝ→ℂ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ=>leftRegionDensity q p.1 p.2):=by
  unfold leftRegionDensity
  apply Measurable.ite _ (intervalHardyDensity_measurable hq) measurable_const
  exact (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd (measurable_const.sub (Real.continuous_sqrt.measurable.comp measurable_fst)))

theorem nearRegionDensity_measurable {q:ℝ→ℂ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ=>nearRegionDensity q p.1 p.2):=by
  unfold nearRegionDensity
  apply Measurable.ite _ (intervalHardyDensity_measurable hq) measurable_const
  exact (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_le (measurable_const.sub (Real.continuous_sqrt.measurable.comp measurable_fst)) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.add (Real.continuous_sqrt.measurable.comp measurable_fst))))

theorem intervalHardyDensity_split_le (q:ℝ→ℂ) (t x:ℝ):
    (if t≤1 then intervalHardyDensity q t x else 0)≤
      nearRegionDensity q t x+rightRegionDensity q t x+leftRegionDensity q t x:=by
  by_cases ht:t≤1
  · rw [if_pos ht]
    by_cases hR:1+Real.sqrt t≤x
    · have h:rightRegionDensity q t x=intervalHardyDensity q t x:=if_pos ⟨ht,hR⟩
      rw [h];exact le_trans (le_add_self) (le_add_right le_rfl)
    · by_cases hL:x≤ -1-Real.sqrt t
      · rw [leftRegionDensity,if_pos ⟨ht,hL⟩];exact le_add_left le_rfl
      · rw [nearRegionDensity,if_pos ⟨ht,(lt_of_not_ge hL).le,(lt_of_not_ge hR).le⟩]
        exact le_trans le_self_add le_self_add
  · simp [ht]

theorem rightRegionDensity_bound {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,‖q y‖≤M):
    ∫⁻ t in Ioi 0,∫⁻ x:ℝ,rightRegionDensity q t x≤
      (ENNReal.ofReal hardyExteriorConstant*48)*intervalInputEnergy q:=by
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  let F:ℝ×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal (if p.2≤1∧Real.sqrt p.2≤p.1 then
      ‖intervalHeatGrad p.2 q (1+p.1)‖^2/intervalW p.2 (1+p.1) else 0)
  have hm:Measurable F:=by
    have h:(fun p:ℝ×ℝ=>rightRegionDensity q p.2 (1+p.1))=F:=by
      funext p
      unfold rightRegionDensity F intervalHardyDensity
      by_cases H:p.2≤1∧Real.sqrt p.2≤p.1
      · have H':p.2≤1∧1+Real.sqrt p.2≤1+p.1:=⟨H.1,by linarith [H.2]⟩
        simp [H,H']
      · have H':¬(p.2≤1∧1+Real.sqrt p.2≤1+p.1):=fun h=>H ⟨h.1,by linarith [h.2]⟩
        simp [H,H']
    rw [←h]
    exact (rightRegionDensity_measurable hq).comp (measurable_snd.prodMk (measurable_const.add measurable_fst))
  have HP:=exteriorHardy_lintegral_bound hq hM hbd
  change (∫⁻ p:ℝ×ℝ,F p ∂(μ.prod μ))≤_ at HP
  rw [lintegral_prod_symm _ hm.aemeasurable,intervalInputEnergy_gShift] at HP
  apply le_trans _ HP
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have H:∫⁻ x:ℝ,rightRegionDensity q t x=∫⁻ a:ℝ,rightRegionDensity q t (1+a):=
    (lintegral_add_left_eq_self (rightRegionDensity q t) 1).symm
  rw [H,←lintegral_indicator measurableSet_Ioi]
  apply le_of_eq
  apply lintegral_congr
  intro a
  unfold rightRegionDensity F intervalHardyDensity
  by_cases h:t≤1∧Real.sqrt t≤a
  · have ha:0<a:=(Real.sqrt_pos.mpr ht).trans_le h.2
    simp [h,show t≤1∧1+Real.sqrt t≤1+a from ⟨h.1,by linarith [h.2]⟩,show a∈Ioi (0:ℝ) from ha]
  · have hn:¬(t≤1∧1+Real.sqrt t≤1+a):=fun hh=>h ⟨hh.1,by linarith [hh.2]⟩
    by_cases hA:a∈Ioi (0:ℝ) <;> simp [h,hn,hA]

theorem leftRegionDensity_bound {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,‖q y‖≤M):
    ∫⁻ t in Ioi 0,∫⁻ x:ℝ,leftRegionDensity q t x≤
      (ENNReal.ofReal hardyExteriorConstant*48)*intervalInputEnergy q:=by
  have H:=rightRegionDensity_bound (hq.comp measurable_neg) hM (fun y=>hbd (-y))
  change (∫⁻ t in Ioi 0,∫⁻ x:ℝ,rightRegionDensity (fun y=>q (-y)) t x)≤
    (ENNReal.ofReal hardyExteriorConstant*48)*intervalInputEnergy (fun y=>q (-y)) at H
  rw [intervalInputEnergy_reflect] at H
  apply le_trans _ H
  apply lintegral_mono
  intro t
  change (∫⁻ x:ℝ,leftRegionDensity q t x)≤∫⁻ x:ℝ,rightRegionDensity (fun y=>q (-y)) t x
  rw [←lintegral_neg_eq_self (leftRegionDensity q t)]
  apply le_of_eq
  apply lintegral_congr
  intro x
  unfold leftRegionDensity rightRegionDensity intervalHardyDensity
  have he:t≤1∧-x≤ -1-Real.sqrt t↔t≤1∧1+Real.sqrt t≤x:=by
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩
  by_cases ht:t≤1∧1+Real.sqrt t≤x
  · rw [if_pos (he.mpr ht),if_pos ht,intervalHeatGrad_reflect,intervalW_reflect,norm_neg]
  · rw [if_neg (fun h=>ht (he.mp h)),if_neg ht]

theorem nearRegionDensity_pointwise_le (q:ℝ→ℂ) {t:ℝ} (ht:0<t) (x:ℝ):
    nearRegionDensity q t x≤ENNReal.ofReal (nearWeightConstant⁻¹)*ENNReal.ofReal (‖intervalHeatGrad t q x‖^2):=by
  unfold nearRegionDensity intervalHardyDensity
  by_cases hx:t≤1∧-1-Real.sqrt t≤x∧x≤1+Real.sqrt t
  · rw [if_pos hx,←ENNReal.ofReal_mul (inv_nonneg.mpr nearWeightConstant_pos.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ nearWeightConstant_pos (intervalW_near_lower ht hx.1 hx.2.1 hx.2.2)) (sq_nonneg _)
  · rw [if_neg hx];exact zero_le _

theorem nearRegionDensity_bound {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,‖q y‖≤M):
    ∫⁻ t in Ioi 0,∫⁻ x:ℝ,nearRegionDensity q t x≤
      ENNReal.ofReal nearWeightConstant⁻¹*(1/2:ℝ≥0∞)*intervalInputEnergy q:=by
  let G:ℝ×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖intervalHeatGrad p.1 q p.2‖^2)
  let C:=ENNReal.ofReal nearWeightConstant⁻¹
  have hG:Measurable G:=(intervalGradSq_joint_measurable hq).ennreal_ofReal
  have hMG:Measurable (fun t:ℝ=>∫⁻ x:ℝ,G (t,x)):=hG.lintegral_prod_right' (ν:=volume)
  have H:=true_interval_grad_energy hq hM (hbd:=hbd)
  have he:∀ t:ℝ,(∫⁻ x:ℝ,C*G (t,x))=C*(∫⁻ x:ℝ,G (t,x)):=fun t=>
    lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id))
  calc
    _≤∫⁻ t in Ioi 0,∫⁻ x:ℝ,C*G (t,x):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact lintegral_mono (nearRegionDensity_pointwise_le q ht)
    _=C*∫⁻ t in Ioi 0,∫⁻ x:ℝ,G (t,x):=by simp_rw [he,lintegral_const_mul _ hMG]
    _≤_:=by change C*∫⁻ t in Ioi 0,∫⁻ x:ℝ,ENNReal.ofReal (‖intervalHeatGrad t q x‖^2)≤_;rw [mul_assoc];exact mul_le_mul_left' H _

theorem true_interval_hardy {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,‖q y‖≤M):
    ∫⁻ t in Ioc 0 1,∫⁻ x:ℝ,intervalHardyDensity q t x≤
      (ENNReal.ofReal (nearWeightConstant⁻¹)*(1/2)+(ENNReal.ofReal hardyExteriorConstant*48)*2)*intervalInputEnergy q:=by
  -- Use the actual nonnegative partition of the time-space domain.
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  have hS:Ioc (0:ℝ) 1=Iic 1∩Ioi 0:=by ext t;simp [and_comm]
  rw [hS,←Measure.restrict_restrict measurableSet_Iic,←lintegral_indicator measurableSet_Iic]
  calc
    _≤∫⁻ t,∫⁻ x:ℝ,(nearRegionDensity q t x+rightRegionDensity q t x+leftRegionDensity q t x) ∂volume ∂μ:=by
      apply lintegral_mono
      intro t
      by_cases H:t≤1
      · rw [indicator_of_mem (show t∈Iic (1:ℝ) from H)]
        apply lintegral_mono
        intro x
        simpa [H] using intervalHardyDensity_split_le q t x
      · rw [indicator_of_notMem (show t∉Iic (1:ℝ) from H)]
        exact zero_le _
    _=(∫⁻ t,∫⁻ x:ℝ,nearRegionDensity q t x ∂volume ∂μ)+
      (∫⁻ t,∫⁻ x:ℝ,rightRegionDensity q t x ∂volume ∂μ)+
      (∫⁻ t,∫⁻ x:ℝ,leftRegionDensity q t x ∂volume ∂μ):=by
      have hn:=nearRegionDensity_measurable hq
      have hr:=rightRegionDensity_measurable hq
      have hl:=leftRegionDensity_measurable hq
      have hN:Measurable (fun t:ℝ=>∫⁻ x:ℝ,nearRegionDensity q t x):=hn.lintegral_prod_right' (ν:=volume)
      have hR:Measurable (fun t:ℝ=>∫⁻ x:ℝ,rightRegionDensity q t x):=hr.lintegral_prod_right' (ν:=volume)
      have hL:Measurable (fun t:ℝ=>∫⁻ x:ℝ,leftRegionDensity q t x):=hl.lintegral_prod_right' (ν:=volume)
      have H:∀ t:ℝ,(∫⁻ x:ℝ,(nearRegionDensity q t x+rightRegionDensity q t x+leftRegionDensity q t x))=
          (∫⁻ x:ℝ,nearRegionDensity q t x)+(∫⁻ x:ℝ,rightRegionDensity q t x)+(∫⁻ x:ℝ,leftRegionDensity q t x):=by
        intro t
        have hNL:(Measurable (nearRegionDensity q t)):=
          hn.comp (measurable_const.prodMk measurable_id)
        have hRL:(Measurable (rightRegionDensity q t)):=
          hr.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_add_left (hNL.add hRL),lintegral_add_left hNL]
      simp_rw [H,lintegral_add_left (hN.add hR),lintegral_add_left hN]
    _≤_:=by
      have hN:=nearRegionDensity_bound hq hM hbd
      have hR:=rightRegionDensity_bound hq hM hbd
      have hL:=leftRegionDensity_bound hq hM hbd
      exact (add_le_add (add_le_add hN hR) hL).trans (by ring_nf;exact le_rfl)

end
end R248.Actual
