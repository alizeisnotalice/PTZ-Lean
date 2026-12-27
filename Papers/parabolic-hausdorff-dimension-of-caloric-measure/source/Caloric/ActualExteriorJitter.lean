import Caloric.ActualIntegralTailBound
import Caloric.ActualRenewalTransport
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual exterior release response j, its real lower/upper
renewal tail, derivative-jitter bound and expected Palm excess.
The expectation uses the genuinely independent exponential gap
sample already constructed, not assumed renewal constants. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral

lemma exteriorB_integrable_unit {r:ℝ} (hr:0<r) :
    IntervalIntegrable (fun h=>exteriorB h r) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)]
  unfold exteriorB
  apply continuous_sqrt.continuousOn.div
    ((continuous_const.mul (continuous_id.add_const r)).continuousOn)
  intro h hh
  exact ne_of_gt (mul_pos (by positivity) (add_pos_of_nonneg_of_pos hh.1 hr))

lemma sqrt_integral_unit : (∫ h:ℝ in 0..1,√h)=2/3 := by
  simp_rw [sqrt_eq_rpow]
  rw [integral_rpow (r:=1/2) (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]

lemma exteriorJ_upper {r:ℝ} (hr:0<r) : exteriorJ r≤pairPower r/(3*π) := by
  rw [←exteriorB_integral_eq_J hr,pairPower_rpow hr]
  have hI : IntervalIntegrable (fun h:ℝ=>√h/(2*π*r^(3/2:ℝ))) volume 0 1 :=
    (continuous_sqrt.div_const _).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on (by norm_num) (exteriorB_integrable_unit hr) hI
    (fun h hh=>exteriorB_upper hh.1 hr)
  rw [intervalIntegral.integral_div,sqrt_integral_unit] at h
  apply h.trans_eq
  rw [show (-3/2:ℝ)= -(3/2) by ring,Real.rpow_neg hr.le]
  ring

lemma exteriorJ_lower_tail {r:ℝ} (hr:pairSpacing≤r) :
    (1-1/pairSpacing)*pairPower r/(3*π)≤exteriorJ r := by
  have hP : 0<pairSpacing := by norm_num [pairSpacing]
  have hr0 := hP.trans_le hr
  let F (h:ℝ) := (1-1/pairSpacing)*√h/(2*π*r^(3/2:ℝ))
  have hI : IntervalIntegrable F volume 0 1 :=
    ((continuous_const.mul continuous_sqrt).div_const _).intervalIntegrable _ _
  have hL (h:ℝ) (hh:h∈Icc 0 1) : F h≤exteriorB h r := by
    have hE : r^(3/2:ℝ)=√r*r := by
      rw [sqrt_eq_rpow]
      calc
        _=r^(1/2:ℝ)*r^(1:ℝ) := by rw [←rpow_add hr0];norm_num
        _=_ := by rw [rpow_one]
    have hRatio : (1-1/pairSpacing)*(h+r)≤r := by
      have hC : 0≤1-1/pairSpacing := by norm_num [pairSpacing]
      have hR : (h:ℝ)*(1-1/pairSpacing)≤r/pairSpacing :=
        calc
          _≤1*(1-1/pairSpacing) := mul_le_mul_of_nonneg_right hh.2 hC
          _≤_ := by unfold pairSpacing at *;norm_num at *;linarith
      calc
        _=h*(1-1/pairSpacing)+r-r/pairSpacing := by ring
        _≤r := by linarith
    unfold F exteriorB
    rw [hE]
    apply (div_le_div_iff₀ (by positivity) (mul_pos (by positivity) (add_pos_of_nonneg_of_pos hh.1 hr0))).2
    have hG : 0≤2*π*√r*√h := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hRatio hG]
  have h := intervalIntegral.integral_mono_on (by norm_num) hI (exteriorB_integrable_unit hr0) hL
  rw [exteriorB_integral_eq_J hr0] at h
  unfold F at h
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,sqrt_integral_unit] at h
  apply le_trans _ h
  rw [pairPower_rpow hr0,show (-3/2:ℝ)= -(3/2) by ring,Real.rpow_neg hr0.le]
  ring_nf <;> exact le_rfl

lemma exteriorJ_derivative_bound {r t:ℝ} (hr:0<r) (h:r≤t) :
    -1/(2*π*r^(5/2:ℝ))≤-1/(2*π*t^(3/2:ℝ)*(1+t)) := by
  have ht := hr.trans_le h
  have hP : 0<π := pi_pos
  rw [neg_div,neg_div]
  apply neg_le_neg
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : r^(5/2:ℝ)≤t^(5/2:ℝ) := rpow_le_rpow hr.le h (by norm_num)
  have h2 : t^(5/2:ℝ)≤t^(3/2:ℝ)*(1+t) := by
    have he : t^(5/2:ℝ)=t^(3/2:ℝ)*t := by
      rw [show (5/2:ℝ)=3/2+1 by norm_num,rpow_add ht,rpow_one]
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith) (rpow_nonneg ht.le _)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : 0≤2*π)
  simpa [mul_assoc] using h3

theorem exteriorJ_shift_error {r D:ℝ} (hr:0<r) (hD:0≤D) :
    0≤exteriorJ r-exteriorJ (r+D) ∧
      exteriorJ r-exteriorJ (r+D)≤D/(2*π*r^(5/2:ℝ)) := by
  let C := 1/(2*π*r^(5/2:ℝ))
  let F (t:ℝ) := exteriorJ t+C*t
  have hF (t:ℝ) (ht:0<t) : HasDerivAt F (-1/(2*π*t^(3/2:ℝ)*(1+t))+C) t :=
    by
      convert (exteriorJ_hasDerivAt ht).add ((hasDerivAt_id t).const_mul C) using 1
      · rfl
      · simp
  have hMono : MonotoneOn F (Icc r (r+D)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hF t (hr.trans_le ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      exact (hF t (hr.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := (interior_subset ht).1
      rw [(hF t (hr.trans_le ht')).deriv]
      have hd := exteriorJ_derivative_bound hr ht'
      unfold C
      simp only [neg_div] at hd ⊢
      linarith
  have h1 := exteriorJ_antitone hr (show r≤r+D by linarith)
  have h2 := hMono ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
  unfold F at h2
  constructor
  · exact sub_nonneg.2 h1
  · rw [show D/(2*π*r^(5/2:ℝ))=C*D by unfold C;ring]
    nlinarith

def olderPalmExcess (ω:RenewalSample) (k:ℕ) : ℝ :=
  ∑ i ∈ Finset.range k,max 0 (ω (-(i:ℤ)-1))

lemma olderPalmExcess_nonneg (ω:RenewalSample) (k:ℕ) : 0≤olderPalmExcess ω k := by
  exact Finset.sum_nonneg fun i hi=>le_max_left _ _

theorem olderPalmExcess_measurable (k:ℕ) : Measurable (fun ω=>olderPalmExcess ω k) := by
  unfold olderPalmExcess
  exact Finset.measurable_sum _ (fun i hi=>measurable_const.max (measurable_pi_apply _))

theorem olderPalmExcess_exact (ω:RenewalSample) (k:ℕ) :
    -palmOnset ω (-(k:ℤ))=k*pairSpacing+olderPalmExcess ω k := by
  cases k with
  | zero => simp [palmOnset,olderPalmExcess]
  | succ k =>
    rw [show -((k+1:ℕ):ℤ)=Int.negSucc k by omega]
    unfold palmOnset olderPalmExcess renewalGap pairSpacing
    simp_rw [Finset.sum_add_distrib]
    simp <;> ring

theorem olderPalmExcess_mean (k:ℕ) :
    (∫⁻ ω,ENNReal.ofReal (olderPalmExcess ω k) ∂renewalPalm)=(k:ℝ≥0∞) := by
  unfold olderPalmExcess
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i hi=>le_max_left _ _)]
  have hMeas (i:ℕ):Measurable (fun ω:RenewalSample=>ENNReal.ofReal (max 0 (ω (-(i:ℤ)-1)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_pi_apply (-(i:ℤ)-1)))
  rw [lintegral_finsetSum _ (fun i _=>hMeas i)]
  have h (i:ℕ) :
      (∫⁻ ω,ENNReal.ofReal (max 0 (ω (-(i:ℤ)-1))) ∂renewalPalm)=1 := by
    have hm := Measure.infinitePi_map_eval (fun _ : ℤ=>unitExponential) (-(i:ℤ)-1)
    change Measure.map (fun ω:RenewalSample=>ω (-(i:ℤ)-1)) renewalPalm=unitExponential at hm
    have hE : Measurable (fun ω:RenewalSample=>ω (-(i:ℤ)-1)):=measurable_pi_apply _
    have hF : Measurable (fun t:ℝ=>ENNReal.ofReal (max 0 t)):=ENNReal.measurable_ofReal.comp (measurable_const.max measurable_id)
    calc
      _=∫⁻t,ENNReal.ofReal (max 0 t)∂Measure.map (fun ω=>ω (-(i:ℤ)-1)) renewalPalm := (lintegral_map hF hE).symm
      _=_ := by rw [hm];exact unitExponential_max_lintegral
  simp_rw [h]
  simp

end Caloric.Actual
