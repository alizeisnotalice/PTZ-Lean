import Mathlib
namespace R324
open Finset Set Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000

/-- Uniform finite dyadic two-tail summation. The index set may be any
finite subset of Z, so this is not a fixed-scale truncation claim. -/
theorem dyadic_two_tail_sum (a:ℤ→ℝ≥0∞)(S:Finset ℤ)(k:ℤ)(A B q:ℝ≥0∞)
    (hL:∀j,j<k→a j≤A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat))
    (hR:∀j,k≤j→a j≤B*q^((j-k).toNat)):
    ∑j∈S,a j≤2*A+B*(1-q)⁻¹:=by
  let L:=S.filter (fun j=>j<k)
  let R:=S.filter (fun j=>¬j<k)
  have hSum:(∑j∈L,a j)+(∑j∈R,a j)=∑j∈S,a j:=Finset.sum_filter_add_sum_filter_not S _ a
  have hL1:(∑j∈L,a j)≤A*(∑'n:ℕ,((2:ℝ≥0∞)⁻¹)^n):=by
    calc
      _≤∑j∈L,A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat):=
        Finset.sum_le_sum (fun j hj=>hL j (Finset.mem_filter.mp hj).2)
      _=A*(∑j∈L,((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat)):=by rw [Finset.mul_sum]
      _=A*(∑n∈L.image (fun j=>(k-j-1).toNat),((2:ℝ≥0∞)⁻¹)^n):=by
        rw [Finset.sum_image]
        intro i hi j hj h
        have hi0:0≤k-i-1:=by have H: i<k:=(Finset.mem_filter.mp hi).2;omega
        have hj0:0≤k-j-1:=by have H: j<k:=(Finset.mem_filter.mp hj).2;omega
        have hEq:=congrArg (fun n:ℕ=>(n:ℤ)) h
        simp only [Int.toNat_of_nonneg hi0,Int.toNat_of_nonneg hj0] at hEq
        omega
      _≤_:=mul_le_mul_left' (ENNReal.sum_le_tsum _) _
  have hR1:(∑j∈R,a j)≤B*(∑'n:ℕ,q^n):=by
    calc
      _≤∑j∈R,B*q^((j-k).toNat):=
        Finset.sum_le_sum (fun j hj=>hR j (le_of_not_gt (Finset.mem_filter.mp hj).2))
      _=B*(∑j∈R,q^((j-k).toNat)):=by rw [Finset.mul_sum]
      _=B*(∑n∈R.image (fun j=>(j-k).toNat),q^n):=by
        rw [Finset.sum_image]
        intro i hi j hj h
        have hi0:0 ≤ i-k:=sub_nonneg.mpr (le_of_not_gt (Finset.mem_filter.mp hi).2)
        have hj0:0 ≤ j-k:=sub_nonneg.mpr (le_of_not_gt (Finset.mem_filter.mp hj).2)
        have hEq:=congrArg (fun n:ℕ=>(n:ℤ)) h
        simp only [Int.toNat_of_nonneg hi0,Int.toNat_of_nonneg hj0] at hEq
        omega
      _≤_:=mul_le_mul_left' (ENNReal.sum_le_tsum _) _
  rw [ENNReal.tsum_geometric,show (1-(2:ℝ≥0∞)⁻¹)⁻¹=2 by norm_num,mul_comm A 2] at hL1
  rw [ENNReal.tsum_geometric] at hR1
  rw [←hSum]
  exact add_le_add hL1 hR1

lemma dyadicFrequency_base (ρ:ℝ)(hρ:0<ρ):∃k:ℤ,1≤(2:ℝ)^k*ρ∧(2:ℝ)^k*ρ<2:=by
  obtain ⟨m,hm⟩:=exists_mem_Ico_zpow hρ (by norm_num:1<(2:ℝ))
  refine ⟨-m,?_ ,?_⟩
  · rw [zpow_neg,←div_eq_inv_mul]
    exact (one_le_div (zpow_pos (by norm_num) _)).mpr hm.1
  · rw [zpow_neg,←div_eq_inv_mul]
    exact (div_lt_iff₀ (zpow_pos (by norm_num) _)).mpr (by simpa [zpow_add₀ (by norm_num: (2:ℝ)≠0),mul_comm] using hm.2)
end
end R324
