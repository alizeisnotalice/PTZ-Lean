import Caloric.ActualCycleEntropy
import Caloric.ActualEntropyAppendix

/-! Strict original signed cycle gain. The numerical panel
inequalities alone do not imply this: the exact physical two-label
error, early singular interval and far range are joined here. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Filter MeasureTheory ProbabilityTheory Real

lemma literal_pair_entropy_replacement_numeric :
    15*(2*pairCap*pairWidth/√π)<(649/10000000:ℝ) := by
  have hAQ : certCapHi<10044/10000 := by decide +kernel
  have hAR : (certCapHi:ℝ)<((10044/10000:ℚ):ℝ) := Rat.cast_lt.mpr hAQ
  push_cast at hAR
  have hA : pairCap<10044/10000 :=
    (certCapHi_ge entropy_full_const_OK.1 entropy_full_const_OK.2).2.trans_lt hAR
  have hP:((1772/1000:ℝ))<√π := by
    have h0 := sq_sqrt pi_pos.le
    have hs := sqrt_nonneg π
    by_contra! h
    have hSq := pow_le_pow_left₀ hs h 2
    linarith [Real.pi_gt_d20]
  have hDiv:0<√π:=sqrt_pos.2 pi_pos
  rw [mul_comm (15:ℝ),div_mul_eq_mul_div]
  apply (div_lt_iff₀ hDiv).2
  unfold pairWidth
  nlinarith

/-- Original strict signed expected-cycle entropy gain (eq. gain). -/
theorem actual_pair_cycle_entropy_gain :
    (∫p,pairEntropyOnCycle p∂pairCycleMeasure)<(-205/1000:ℝ) := by
  rw [actual_pair_cycle_entropy_formula.2]
  have hM:=actual_medium_entropy_integral_bound
  have hE:=actual_early_entropy_integral_bound
  have hF:=actual_far_entropy_integral_nonpositive
  have hN:=literal_pair_entropy_replacement_numeric
  have hP : (∫r,pairProxy r∂pairMediumVolume)≤(-2183138/10000000:ℝ) := by
    unfold pairMediumVolume pairMediumAge
    rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le pairWidth_sq_lt_25.le]
    exact actual_entropy_appendix_proxy
  have hD : pairJitterCoeff*(∫r,pairDrift r∂pairMediumVolume)≤(120801/10000000:ℝ) := by
    unfold pairMediumVolume pairMediumAge
    rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le pairWidth_sq_lt_25.le]
    exact actual_entropy_appendix_jitter
  change (∫p,pairEntropyOnCycle p∂pairMediumMeasure)≤_ at hM
  linarith

end Caloric.Actual
