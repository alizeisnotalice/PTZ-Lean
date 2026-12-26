import R324.ActualGaussianSemigroup
import R324.ActualDyadicFrequencyBounds
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def heatScale (j:ℤ):ℝ≥0:=((2:ℝ≥0)^j)^2
lemma heatScale_pos (j:ℤ):0<heatScale j:=by unfold heatScale;positivity
lemma heatScale_mono:Monotone heatScale:=by
  intro i j hij
  unfold heatScale
  exact pow_le_pow_left' (zpow_le_zpow_right₀ (by norm_num) hij) 2

def frequencySize (j:ℤ)(ξ:Plane):ℝ:=(2:ℝ)^j*(2*π*‖ξ‖)
def heatPhi (j:ℤ)(ξ:Plane):ℝ:=Real.exp (-(frequencySize j ξ)^2/2)
def heatPhiDiff (j:ℤ)(ξ:Plane):ℝ:=heatPhi j ξ-heatPhi (j+1) ξ

lemma heatPhi_eq_multiplier (j:ℤ)(ξ:Plane):gaussianMultiplier (heatScale j) ξ=(heatPhi j ξ:ℂ):=by
  rw [actual_gaussianMultiplier]
  unfold heatPhi frequencySize heatScale
  apply congrArg Complex.ofReal
  apply congrArg Real.exp
  push_cast
  ring
lemma frequencySize_succ (j:ℤ)(ξ:Plane):frequencySize (j+1) ξ=2*frequencySize j ξ:=by
  unfold frequencySize
  rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]
  ring
lemma frequencySize_nonneg (j:ℤ)(ξ:Plane):0≤frequencySize j ξ:=by unfold frequencySize;positivity
lemma heatPhi_pos (j:ℤ)(ξ:Plane):0<heatPhi j ξ:=Real.exp_pos _
lemma heatPhi_le_one (j:ℤ)(ξ:Plane):heatPhi j ξ≤1:=Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
lemma heatPhiDiff_nonneg (j:ℤ)(ξ:Plane):0≤heatPhiDiff j ξ:=by
  unfold heatPhiDiff heatPhi
  rw [frequencySize_succ,sub_nonneg]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (frequencySize j ξ)]
lemma heatPhiDiff_le_left (j:ℤ)(ξ:Plane):heatPhiDiff j ξ≤heatPhi j ξ:=sub_le_self _ (heatPhi_pos _ _).le

lemma one_sub_heatPhi_low (j:ℤ)(ξ:Plane):1-heatPhi j ξ≤(frequencySize j ξ)^2/2:=by
  unfold heatPhi
  have h:=Real.add_one_le_exp (-(frequencySize j ξ)^2/2)
  linarith
lemma heatPhi_high (j:ℤ){ξ:Plane}(hξ:0 < ‖ξ‖):heatPhi j ξ≤2/(frequencySize j ξ)^2:=by
  let t:=frequencySize j ξ
  have ht:0<t:=by unfold t frequencySize;positivity
  have hE:t^2/2≤Real.exp (t^2/2):=by linarith [Real.add_one_le_exp (t^2/2)]
  unfold heatPhi
  change Real.exp (-(t^2)/2)≤2/t^2
  rw [show -(t^2)/2=-(t^2/2) by ring,Real.exp_neg]
  exact (inv_anti₀ (by positivity:0<t^2/2) hE).trans_eq (by field_simp <;> ring)
lemma heatPhiDiff_low (j:ℤ)(ξ:Plane):heatPhiDiff j ξ≤2*(frequencySize j ξ)^2:=by
  unfold heatPhiDiff
  refine (sub_le_sub_right (heatPhi_le_one _ _) _).trans ?_
  have h:=one_sub_heatPhi_low (j+1) ξ
  rw [frequencySize_succ] at h
  exact h.trans_eq (by ring)
lemma heatPhiDiff_high (j:ℤ){ξ:Plane}(hξ:0 < ‖ξ‖):heatPhiDiff j ξ≤2/(frequencySize j ξ)^2:=
  (heatPhiDiff_le_left j ξ).trans (heatPhi_high j hξ)

def dyadicDistance (j c:ℤ):ℕ:=(j-c).natAbs
lemma frequencySize_from_center (j c:ℤ)(ξ:Plane):
    frequencySize j ξ=(2:ℝ)^(j-c)*frequencySize c ξ:=by
  unfold frequencySize
  rw [zpow_sub₀ (by norm_num:(2:ℝ)≠0)]
  field_simp
  <;> ring
lemma distance_low {j c:ℤ}(h:j ≤ c):dyadicDistance j c=(c-j).toNat:=by unfold dyadicDistance;omega
lemma distance_high {j c:ℤ}(h:c ≤ j):dyadicDistance j c=(j-c).toNat:=by unfold dyadicDistance;omega

/-- Localized Gaussian frequency difference, with an exact dyadic
two-sided geometric majorant about the frequency center. -/
theorem heatPhiDiff_geometric {c:ℤ}{ξ:Plane}(hξ:0 < ‖ξ‖)
    (hC:1≤frequencySize c ξ∧frequencySize c ξ<2)(j:ℤ):
    heatPhiDiff j ξ≤8*((2:ℝ)⁻¹)^(2*dyadicDistance j c):=by
  by_cases hj:j ≤ c
  · let l:=dyadicDistance j c
    have hL:(l:ℤ)=c-j:=by rw [show l=(c-j).toNat from distance_low hj,Int.toNat_of_nonneg (by omega)]
    have hE:frequencySize j ξ=(2:ℝ)⁻¹^l*frequencySize c ξ:=by
      rw [frequencySize_from_center j c ξ,show j-c=-(l:ℤ) by omega,zpow_neg,zpow_natCast,inv_pow]
    have hU:frequencySize j ξ≤2*((2:ℝ)⁻¹)^l:=by
      rw [hE]
      exact (mul_le_mul_of_nonneg_left hC.2.le (by positivity)).trans_eq (mul_comm _ _)
    refine (heatPhiDiff_low j ξ).trans ?_
    have hh:=pow_le_pow_left₀ (frequencySize_nonneg _ _) hU 2
    calc
      _≤2*(2*((2:ℝ)⁻¹)^l)^2:=mul_le_mul_of_nonneg_left hh (by norm_num)
      _=_:=by rw [mul_pow,←pow_mul,mul_comm l 2];ring
  · have hj':c ≤ j:=le_of_lt (lt_of_not_ge hj)
    let l:=dyadicDistance j c
    have hL:(l:ℤ)=j-c:=by rw [show l=(j-c).toNat from distance_high hj',Int.toNat_of_nonneg (by omega)]
    have hE:frequencySize j ξ=(2:ℝ)^l*frequencySize c ξ:=by
      rw [frequencySize_from_center j c ξ,←hL,zpow_natCast]
    have hLo:(2:ℝ)^l≤frequencySize j ξ:=by
      rw [hE]
      exact le_mul_of_one_le_right (by positivity) hC.1
    refine (heatPhiDiff_high j hξ).trans ?_
    calc
      _≤2/((2:ℝ)^l)^2:=div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hLo 2)
      _=2*((2:ℝ)⁻¹)^(2*l):=by rw [←pow_mul,div_eq_mul_inv,←inv_pow,mul_comm l 2]
      _≤_:=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
end
end R324
