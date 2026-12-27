import Caloric.ActualLateReleaseKernel
import Caloric.ActualL8CouplingConstants
import Caloric.ActualPairOpenGate

/-! All later-window transition tests are dominated by the scalar
measure coefficient (32/125) (j-i)^(-3/2) √h. This weaker constant
than the source's pointwise derivative estimate still gives <1/2
for the actual whole-time renewal row. Use actual h integral 2/3. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory Topology BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset

def steadyWindowCoefficient (n:ℕ):ℝ≥0∞:=ENNReal.ofReal ((32/125)*pairPower (n+1:ℕ))

lemma actual_steady_coeff_sum_bound : (∑'n:ℕ,steadyWindowCoefficient n)*(ENNReal.ofReal (2/3:ℝ))≤1/2:=by
  have hs:=actual_pairPower_nat_summable.mul_left (32/125:ℝ)
  have hn:∀n:ℕ,0≤(32/125:ℝ)*pairPower (n+1:ℕ):=by
    intro n;exact mul_nonneg (by norm_num) (pairPower_pos (by positivity)).le
  unfold steadyWindowCoefficient
  have hN:0≤∑'n:ℕ,pairPower (n+1:ℕ):=tsum_nonneg (fun n=>(pairPower_pos (by positivity)).le)
  rw [←ENNReal.ofReal_tsum_of_nonneg hn hs,tsum_mul_left,←ENNReal.ofReal_mul (mul_nonneg (by norm_num :0≤(32/125:ℝ)) hN)]
  rw [show (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) by norm_num [ENNReal.ofReal_div_of_pos]]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [actual_pairPower_nat_sum_bound]

lemma actual_steady_window_coeff {i j:ℤ}(hij:i<j){h:ℝ}(hh:0≤h):
    ENNReal.ofReal (32*√h/(√π*(25*((j-i):ℝ))^(3/2:ℝ)))≤
      steadyWindowCoefficient ((j-i-1).toNat)*ENNReal.ofReal (√h):=by
  have hN:0<((j-i):ℝ):=by exact_mod_cast (show (0:ℤ)<j-i by omega)
  have hEq:((j-i-1).toNat+1:ℕ)=(j-i).toNat:=by omega
  have hCast:(((j-i-1).toNat+1:ℕ):ℝ)=((j-i):ℝ):=by rw [hEq];exact_mod_cast Int.toNat_of_nonneg (show 0≤j-i by omega)
  have hP:1≤√π:=by nlinarith [sq_sqrt pi_pos.le,sqrt_nonneg π,Real.pi_gt_three]
  have h25:(25:ℝ)^(3/2:ℝ)=125:=by
    rw [show (3/2:ℝ)=1+1/2 by ring,rpow_add (by norm_num),rpow_one,←sqrt_eq_rpow];norm_num
  unfold steadyWindowCoefficient
  rw [pairPower_rpow (by positivity),hCast]
  -- Split the positive real power by multiplicative base, not exponent.
  have hPow:(25*((j-i):ℝ))^(3/2:ℝ)=125*((j-i):ℝ)^(3/2:ℝ):=by rw [mul_rpow (by norm_num) hN.le,h25]
  rw [hPow,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he:((j-i):ℝ)^(-3/2:ℝ)=(((j-i):ℝ)^(3/2:ℝ))⁻¹:=by rw [show (-3/2:ℝ)= -(3/2:ℝ) by ring,rpow_neg hN.le]
  rw [he]
  let B:=((j-i):ℝ)^(3/2:ℝ)
  have hB:0<B:=rpow_pos_of_pos hN _
  change 32*√h/(√π*(125*B))≤(32/125)*B⁻¹*√h
  have hD:1≤√π:=hP
  have he':(32/125)*B⁻¹*√h=32*√h/(125*B):=by ring
  rw [he']
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hD (show 0≤125*B by positivity)]

lemma actual_window_sqrt_integral (w:RenewalPhase)(i:ℤ):
    (∫⁻t in actualRenewalWindow w i,ENNReal.ofReal (√(renewalOnset w i+1-t)))=ENNReal.ofReal (2/3:ℝ):=by
  unfold actualRenewalWindow
  let d:=renewalOnset w i+1
  have he:(Ioo (renewalOnset w i) (renewalOnset w i+1):Set ℝ)=Ioo (d-1) d:=by unfold d;rw [add_sub_cancel_right]
  rw [he]
  let f(t:ℝ):ℝ≥0∞:=ENNReal.ofReal (√(d-t))
  have hf:Measurable f:=ENNReal.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))
  change (∫⁻t in Ioo (d-1) d,f t)=_
  rw [lintegral_reflected_unit_interval d hf]
  simp_rw [show ∀h:ℝ,f (d-h)=ENNReal.ofReal (√h) from fun h=>by unfold f;congr 2;ring]
  have hI:IntegrableOn (fun h:ℝ=>√h) (Ioo (0:ℝ) 1):=Real.continuous_sqrt.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>sqrt_nonneg _),actual_residual_sqrt_integral]

end Caloric.Actual
