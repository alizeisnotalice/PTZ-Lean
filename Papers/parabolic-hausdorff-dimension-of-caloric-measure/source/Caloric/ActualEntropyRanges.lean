import Caloric.ActualEntropyTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Signed entropy estimates in the three actual age ranges, and
literal first and second order scalar budgets. These are unconditional
real inequalities, separate from the physical proof of their density
hypotheses. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Filter Real MeasureTheory intervalIntegral

def scalarEntropy (u:ℝ) := u*log u

lemma scalarEntropy_nonpos {u:ℝ} (hu:0≤u) (h1:u≤1) : scalarEntropy u≤0 := by
  exact mul_nonpos_of_nonneg_of_nonpos hu (log_nonpos hu h1)

lemma scalarEntropy_monotone_above_one : MonotoneOn scalarEntropy (Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · intro u hu;exact Real.continuous_mul_log.continuousAt.continuousWithinAt
  · intro u hu
    have hU:1≤u := interior_subset hu
    have hz:0<u := zero_lt_one.trans_le hU
    exact (hasDerivAt_mul_log hz.ne').differentiableAt.differentiableWithinAt
  · intro u hu
    have hz:1≤u := interior_subset hu
    unfold scalarEntropy
    rw [(hasDerivAt_mul_log (zero_lt_one.trans_le hz).ne').deriv]
    linarith [log_nonneg hz]

lemma scalarEntropy_early {r u:ℝ} (hr:0<r) (hR:r≤1) (hu:0≤u) (hU:u≤(√r)⁻¹) :
    scalarEntropy u≤(√r)⁻¹*log (√r)⁻¹ := by
  have hs:0<√r := sqrt_pos.2 hr
  have hi:1≤(√r)⁻¹ := by
    rw [one_le_inv₀ hs]
    simpa using sqrt_le_sqrt hR
  by_cases h:u≤1
  · exact (scalarEntropy_nonpos hu h).trans (mul_nonneg (by positivity) (log_nonneg hi))
  · exact scalarEntropy_monotone_above_one (le_of_not_ge h) hi hU

lemma scalarEntropy_derivative_bound {u:ℝ} (hu:1/100000≤u) (hU:u≤2^19) : |1+log u|≤15 := by
  have h0:0<u:=by linarith
  have hP:=Real.log_two_lt_d9
  have hLo : -(17:ℝ)*log 2≤log u := by
    have h1 : (2:ℝ)^(-17:ℤ)≤u := by norm_num at *;linarith
    have h := log_le_log (by positivity :0<(2:ℝ)^(-17:ℤ)) h1
    rwa [Real.log_zpow] at h
  have hHi:=log_le_log h0 hU
  rw [log_pow] at hHi
  apply abs_le.2
  norm_num at hHi ⊢
  constructor <;> linarith

theorem actual_entropy_medium_lipschitz {u v:ℝ}
    (hu:u∈Icc (1/100000:ℝ) (2^19)) (hv:v∈Icc (1/100000:ℝ) (2^19)) :
    |scalarEntropy u-scalarEntropy v|≤15*|u-v| := by
  have hDeriv (s:ℝ) (hs:s∈Icc (1/100000:ℝ) (2^19)) : HasDerivAt scalarEntropy (log s+1) s :=
    hasDerivAt_mul_log (by linarith [hs.1])
  let D : Set ℝ := Icc (1/100000:ℝ) (2^19)
  have hBound : ∀ s∈D,‖log s+1‖≤15 := by
    intro s hs
    rw [Real.norm_eq_abs,add_comm]
    exact scalarEntropy_derivative_bound hs.1 hs.2
  have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs=>(hDeriv s hs).hasDerivWithinAt) hBound (convex_Icc (1/100000:ℝ) (2^19)) hv hu
  simpa [Real.norm_eq_abs] using hLip

/-- Actual late-age signed entropy is nonpositive under the literal
comparison F≤1+3R/2 and R≤1/16. -/
theorem actual_entropy_far_nonpositive {F R:ℝ} (hF:1≤F) (hR:0≤R)
    (hSmall:R≤1/16) (hRatio:F≤1+3*R/2) : scalarEntropy F+scalarEntropy R≤0 := by
  have hF0:0<F:=zero_lt_one.trans_le hF
  have hFl := log_le_sub_one_of_pos hF0
  have hFu : F≤1+3/32 := by linarith
  have h1 : scalarEntropy F≤(1+3/32)*3*R/2 := by
    unfold scalarEntropy
    have h := mul_le_mul_of_nonneg_left hFl hF0.le
    have h2 := mul_le_mul hFu (show F-1≤3*R/2 by linarith) (by linarith) (by norm_num :0≤(1+3/32:ℝ))
    nlinarith
  by_cases h0:R=0
  · simp [h0,scalarEntropy] at h1 ⊢
    exact h1
  · have hR0:0<R:=lt_of_le_of_ne hR (Ne.symm h0)
    have hLog:=log_le_log hR0 hSmall
    have he : log (1/16:ℝ)=-(4:ℝ)*log 2 := by
      rw [one_div,log_inv,show (16:ℝ)=2^4 by norm_num,log_pow]
      norm_num
    rw [he] at hLog
    have h2 := mul_le_mul_of_nonneg_left hLog hR
    have h3 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hR
    unfold scalarEntropy at *
    linarith

def earlyEntropyEnvelope (r:ℝ) := 2*(√r)⁻¹*log (√r)⁻¹

/-- Integrability near zero, without treating `Real.log 0` as a
physical boundary value. The primitive has a continuous zero limit. -/
lemma earlyEntropyEnvelope_integrable {b:ℝ} (hb:0<b) (hb1:b≤1) :
    IntervalIntegrable earlyEntropyEnvelope volume 0 (b^2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
  let G (r:ℝ) := 4*r^(-3/4:ℝ)
  have hI : IntegrableOn G (Ioo 0 (b^2)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity : (0:ℝ)≤b^2)).mp
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num :(-1:ℝ)< -3/4)).const_mul _
  have hM : Measurable earlyEntropyEnvelope := by unfold earlyEntropyEnvelope;fun_prop
  apply hI.mono' hM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hR:r≤1 := hr.2.le.trans (by nlinarith)
  have hs:0<√r:=sqrt_pos.2 hr.1
  have hi:1≤(√r)⁻¹ := by rw [one_le_inv₀ hs];simpa using sqrt_le_sqrt hR
  have hlog := log_le_sub_one_of_pos (rpow_pos_of_pos hr.1 (-1/4))
  rw [log_rpow hr.1] at hlog
  have he:log (√r)⁻¹=(-1/2)*log r := by rw [log_inv,sqrt_eq_rpow,log_rpow hr.1];ring
  have hL:log (√r)⁻¹≤2*r^(-1/4:ℝ) := by rw [he];linarith
  unfold earlyEntropyEnvelope G
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤2*(√r)⁻¹*log (√r)⁻¹ from mul_nonneg (by positivity) (log_nonneg hi))]
  apply (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq
  rw [sqrt_eq_rpow,←Real.rpow_neg hr.1.le,show -(1/2:ℝ)=(-1/2:ℝ) by ring]
  calc
    _=4*(r^(-1/2:ℝ)*r^(-1/4:ℝ)) := by ring
    _=_ := by rw [←rpow_add hr.1];norm_num

theorem actual_early_entropy_integral {b:ℝ} (hb:0<b) (hb1:b≤1) :
    (∫r in 0..b^2,earlyEntropyEnvelope r)=4*b*(1-log b) := by
  let F (r:ℝ) := 4*(√r-√r*log (√r))
  have hC : Continuous F := continuous_const.mul (continuous_sqrt.sub (Real.continuous_mul_log.comp continuous_sqrt))
  have hD (r:ℝ) (hr:r∈Ioo (0:ℝ) (b^2)) : HasDerivAt F (earlyEntropyEnvelope r) r := by
    have hs:=Real.hasDerivAt_sqrt hr.1.ne'
    have hLog := (hasDerivAt_mul_log (sqrt_pos.2 hr.1).ne').comp r hs
    have h := (hs.sub hLog).const_mul 4
    unfold F earlyEntropyEnvelope
    convert h using 1
    · rfl
    · rw [log_inv]
      field_simp [ne_of_gt (sqrt_pos.2 hr.1)] <;> ring
  have hZero:F 0=0 := by simp [F]
  have hEnd:F (b^2)=4*b*(1-log b) := by unfold F;rw [sqrt_sq hb.le];ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f:=F) (fa:=F 0) (fb:=F (b^2))
    (by positivity) hD (earlyEntropyEnvelope_integrable hb hb1)
    (hC.continuousAt.continuousWithinAt) (hC.continuousAt.continuousWithinAt),hZero,hEnd,sub_zero]

lemma actual_early_entropy_numeric : 4*pairWidth*(1-log pairWidth)<2057/10000000 := by
  have hP := Real.log_two_lt_d9
  have he : log pairWidth=-(18:ℝ)*log 2 := by
    unfold pairWidth
    rw [one_div,log_inv,log_pow];norm_num
  rw [he]
  norm_num [pairWidth]
  linarith

end Caloric.Actual
