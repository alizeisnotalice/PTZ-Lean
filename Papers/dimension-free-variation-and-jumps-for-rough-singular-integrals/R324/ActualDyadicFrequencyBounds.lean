import R324.ActualAnnularAtomBudget
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1400000
lemma relativeFrequency_low {ρ:ℝ}{k j:ℤ}(hρ:0<ρ)(hk:((2:ℝ)^k)*ρ<2)(hj:j<k):
    (2:ℝ)^j*ρ≤(2:ℝ)⁻¹^((k-j-1).toNat):=by
  let n:ℕ:=(k-j-1).toNat
  have hn:(n:ℤ)=k-j-1:=Int.toNat_of_nonneg (by omega)
  have hjk:j=k-1-(n:ℤ):=by omega
  have he:(2:ℝ)^j*ρ=(2:ℝ)^k*ρ*((2:ℝ)⁻¹^n)/2:=by
    rw [hjk,zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_one,zpow_natCast,inv_pow]
    field_simp
    <;> ring
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right hk.le (show 0≤(2:ℝ)⁻¹^n by positivity)]
lemma relativeFrequency_high {ρ:ℝ}{k j:ℤ}(hk:1≤((2:ℝ)^k)*ρ)(hj:k≤j):
    (2:ℝ)^((j-k).toNat)≤(2:ℝ)^j*ρ:=by
  let n:ℕ:=(j-k).toNat
  have hn:(n:ℤ)=j-k:=Int.toNat_of_nonneg (sub_nonneg.mpr hj)
  have hjk:j=k+(n:ℤ):=by omega
  calc
    (2:ℝ)^n≤(2:ℝ)^k*ρ*(2:ℝ)^n:=le_mul_of_one_le_left (by positivity) hk
    _=(2:ℝ)^j*ρ:=by rw [hjk,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_natCast];ring
end
end R324
