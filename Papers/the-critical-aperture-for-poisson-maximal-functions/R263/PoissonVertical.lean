import R263.ActualKernel
import R263.HeatContinuousMax
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

lemma power_exp_bound (u:ℝ) (hu:0<u):
    u^(3/2:ℝ)*exp (-u)≤4 := by
  have hL:log (u/2)*(3/2:ℝ)≤u:=by
    have h:=Real.log_le_sub_one_of_pos (show 0<u/2 by positivity)
    linarith
  have hr:(u/2)^(3/2:ℝ)≤exp u := by
    rw [Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.mpr hL
  have h2:(2:ℝ)^(3/2:ℝ)≤4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have h3:u^(3/2:ℝ)≤4*exp u := by
    have he:u=2*(u/2):=by ring
    nth_rw 1 [he]
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul h2 hr (Real.rpow_nonneg (by positivity) _) (by norm_num)
  calc
    _ ≤ (4*exp u)*exp (-u):=mul_le_mul_of_nonneg_right h3 (exp_nonneg _)
    _ = 4 := by rw [mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]

lemma k_bound_near {t s:ℝ} (ht:0<t) (hs:0<s):
    k t s≤16/t^2 := by
  let u:=t^2/(4*s)
  have hu:0<u:=by dsimp [u]; positivity
  have hpi:1≤√Real.pi:=by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have he:k t s=(4/(t^2*√Real.pi))*(u^(3/2:ℝ)*exp (-u)) := by
    unfold k
    dsimp [u]
    rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by norm_num) hs.le,
      ← Real.rpow_natCast t 2,← Real.rpow_mul ht.le,show ((2:ℕ):ℝ)*(3/2)=3 by norm_num,
      show (4:ℝ)^(3/2:ℝ)=8 by
        rw [show (3/2:ℝ)=1+1/2 by ring,Real.rpow_add (by norm_num),Real.rpow_one,← Real.sqrt_eq_rpow]
        norm_num,
      Real.rpow_neg hs.le,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    simp only [Real.rpow_natCast]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hs (3/2:ℝ))]
    ring
  rw [he]
  calc
    _ ≤ (4/(t^2*√Real.pi))*4 :=
      mul_le_mul_of_nonneg_left (power_exp_bound u hu) (by positivity)
    _ = 16/(t^2*√Real.pi) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (le_mul_of_one_le_right (sq_nonneg _) hpi)

lemma k_bound_far {t s:ℝ} (ht:0<t) (hs:0<s):
    k t s≤16*t*s^(-(3/2:ℝ)) := by
  have hpi:1≤√Real.pi:=by rw [← Real.sqrt_one];exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have h1:t/(2*√Real.pi)≤16*t:=by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg ht.le (show 0≤√Real.pi-1 by linarith)]
  unfold k
  calc
    _ ≤ t/(2*√Real.pi)*s^(-(3/2:ℝ)) :=
      mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs.le _)

lemma k_bound_envelope {t s:ℝ} (ht:0<t) (hs:0<s):
    k t s≤16*t*(max s (t^2))^(-(3/2:ℝ)) := by
  by_cases h:s≤t^2
  · rw [max_eq_right h]
    have he:16*t*(t^2)^(-(3/2:ℝ))=16/t^2 := by
      rw [← Real.rpow_natCast t 2,← Real.rpow_mul ht.le,show ((2:ℕ):ℝ)*(-(3/2:ℝ)) = -(3:ℝ) by norm_num,
        Real.rpow_neg ht.le,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      field_simp
      ring
    exact he ▸ k_bound_near ht hs
  · rw [max_eq_left (le_of_not_ge h)]
    exact k_bound_far ht hs

def upperWeight (t v:ℝ):ℝ≥0∞ :=
  (Ioi (t^2)).indicator (fun v=>ENNReal.ofReal (24*t*v^(-(5/2:ℝ)))) v
lemma upperWeight_meas (t:ℝ):Measurable (upperWeight t) :=
  ((measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal).indicator measurableSet_Ioi

lemma k_le_tail_weight {t s:ℝ} (ht:0<t) (hs:0<s):
    ENNReal.ofReal (k t s)≤∫⁻ v in Ioi s,upperWeight t v := by
  have hmax:0 < max s (t^2):=hs.trans_le (le_max_left _ _)
  have htail : (∫⁻ v in Ioi s,upperWeight t v)=ENNReal.ofReal (16*t*(max s (t^2))^(-(3/2:ℝ))) := by
    unfold upperWeight
    rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      show Ioi (t^2)∩Ioi s=Ioi (max s (t^2)) by ext v; simp [max_lt_iff,and_comm]]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt (by norm_num: -(5/2:ℝ)< -1) hmax).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv=>mul_nonneg (by positivity) (Real.rpow_nonneg (hmax.trans (mem_Ioi.mp hv)).le _)),
      integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num: -(5/2:ℝ)< -1) hmax]
    congr 1
    rw [show -(5/2:ℝ)+1=-(3/2:ℝ) by norm_num]
    ring
  rw [htail]
  exact ENNReal.ofReal_le_ofReal (k_bound_envelope ht hs)

lemma upperWeight_moment {t:ℝ} (ht:0<t):
    ∫⁻ v, upperWeight t v*ENNReal.ofReal v=48 := by
  have he:(fun v=>upperWeight t v*ENNReal.ofReal v)=
      (Ioi (t^2)).indicator (fun v=>ENNReal.ofReal (24*t*v^(-(3/2:ℝ)))) := by
    funext v
    by_cases hv:v∈Ioi (t^2)
    · have hv0:0<v:=(sq_pos_of_pos ht).trans (mem_Ioi.mp hv)
      simp only [upperWeight,indicator_of_mem hv]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (24*t*v^(-(5/2:ℝ)))*v=24*t*(v^(-(5/2:ℝ))*v^((1:ℝ))) by rw [Real.rpow_one];ring,
        ← Real.rpow_add hv0,show -(5/2:ℝ)+1=-(3/2:ℝ) by norm_num]
    · simp [upperWeight,hv]
  rw [he,lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt (by norm_num:-(3/2:ℝ)< -1) (sq_pos_of_pos ht)).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv=>mul_nonneg (by positivity)
        (Real.rpow_nonneg ((sq_pos_of_pos ht).trans (mem_Ioi.mp hv)).le _)),
    integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num:-(3/2:ℝ)< -1) (sq_pos_of_pos ht)]
  rw [show -(3/2:ℝ)+1=-(1/2:ℝ) by norm_num,← Real.rpow_natCast t 2,← Real.rpow_mul ht.le,
      show ((2:ℕ):ℝ)*(-(1/2:ℝ))=-(1:ℝ) by norm_num,Real.rpow_neg ht.le,Real.rpow_one]
  norm_num
  field_simp
  ring

theorem poisson_vertical_pointwise {d:ℕ} {t:ℝ} (ht:0<t) {g:Space d→ℝ≥0∞} (hg:Measurable g)
    (x:Space d):
    poissonPos t g x ≤ 96*heatContinuousMax g x := by
  let W:ℝ×ℝ→ℝ≥0∞:=fun v=>
    {z:ℝ×ℝ|z.1<z.2}.indicator (fun z=>upperWeight t z.2*heatPos z.1 g x) v
  have hW:Measurable W := (((upperWeight_meas t).comp measurable_snd).mul
    ((timeHeatSlice_measurable hg x).comp measurable_fst)).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  rw [poissonPos_subordination ht hg]
  calc
    _ ≤ ∫⁻ s in Ioi (0:ℝ),∫⁻ v,W (s,v) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have he:(fun v:ℝ=>W (s,v)) = (Ioi s).indicator (fun v=>upperWeight t v*heatPos s g x) := by
        funext v; by_cases hv:s<v <;> simp [W,hv]
      rw [he,lintegral_indicator measurableSet_Ioi,lintegral_mul_const _ (upperWeight_meas t)]
      exact mul_le_mul_right' (k_le_tail_weight ht hs) _
    _ = ∫⁻ v,∫⁻ s in Ioi (0:ℝ),W (s,v) := lintegral_lintegral_swap hW.aemeasurable
    _ ≤ ∫⁻ v,upperWeight t v*ENNReal.ofReal v*(2*heatContinuousMax g x) := by
      apply lintegral_mono
      intro v
      have he:(fun s:ℝ=>W (s,v))=(Iio v).indicator (fun s=>upperWeight t v*heatPos s g x) := by
        funext s; by_cases hs:s<v <;> simp [W,hs]
      change (∫⁻ s in Ioi (0:ℝ),W (s,v))≤upperWeight t v*ENNReal.ofReal v*(2*heatContinuousMax g x)
      rw [he,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
        show Iio v∩Ioi (0:ℝ)=Ioo 0 v by ext z; simp [and_comm],
        lintegral_const_mul _ (timeHeatSlice_measurable hg x),mul_assoc]
      by_cases hv:0<v
      · apply mul_le_mul_left'
        calc
          _ ≤ ∫⁻ s in Ioc 0 v,heatPos s g x :=
            lintegral_mono' (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) le_rfl
          _ = ENNReal.ofReal v*heatAverage v g x := by
            rw [heatAverage,ENNReal.mul_inv_cancel_left (by simp [hv]) ENNReal.ofReal_ne_top]
          _ ≤ _ := mul_le_mul_left' (heatAverage_le_continuousMax hv g x) _
      · have hz:upperWeight t v=0:=by
          unfold upperWeight
          rw [indicator_of_notMem]
          exact fun H=>hv ((sq_pos_of_pos ht).trans (mem_Ioi.mp H))
        simp [hz]
    _ = _ := by
      have hm:Measurable (fun v:ℝ=>upperWeight t v*ENNReal.ofReal v):=(upperWeight_meas t).mul measurable_id.ennreal_ofReal
      rw [lintegral_mul_const _ hm,
        upperWeight_moment ht]
      norm_num [←mul_assoc]
end
end R263
