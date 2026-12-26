import R324.ActualOffsetGeometry
namespace R324
open Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
def halfGeom:ℝ≥0∞:=(2:ℝ≥0∞)⁻¹
lemma halfGeom_le_one:halfGeom≤1:=by unfold halfGeom;norm_num
lemma halfGeom_sum:(1-halfGeom)⁻¹=2:=by unfold halfGeom;norm_num
lemma halfGeom_pow_le {m n:ℕ}(h:m ≤ n):halfGeom^n≤halfGeom^m:=
  pow_le_pow_right_of_le_one' halfGeom_le_one h

theorem centered_geometric_sum (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞)(c:ℤ)(S:Finset ℤ)
    (ha:∀j,a j≤B*halfGeom^dyadicDistance j c):
    ∑j∈S,a j≤4*B:=by
  have hh:=dyadic_two_tail_sum a S c B B halfGeom
    (fun j hj=>by
      refine (ha j).trans (mul_le_mul_left' ?_ _)
      rw [distance_low hj.le]
      exact halfGeom_pow_le (by omega))
    (fun j hj=>by simpa [distance_high hj] using ha j)
  exact hh.trans_eq (by rw [halfGeom_sum];ring)

theorem centered_geometric_right (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞){c k:ℤ}(hk:c ≤ k)(S:Finset ℤ)
    (ha:∀j,a j≤B*halfGeom^dyadicDistance j c):
    ∑j∈S.filter (fun j=>k ≤ j),a j≤2*B*halfGeom^dyadicDistance k c:=by
  have h:=dyadic_high_sum a S k (B*halfGeom^dyadicDistance k c) halfGeom (fun j hj=>by
    refine (ha j).trans_eq ?_
    rw [distance_high hk,distance_high (hk.trans hj),show (j-c).toNat=(k-c).toNat+(j-k).toNat by omega,pow_add,mul_assoc])
  have he:S.filter (fun j=>k ≤ j)=S.filter (fun j=>¬j < k):=by ext j;simp
  rw [he]
  exact h.trans_eq (by rw [halfGeom_sum];ring)

theorem centered_geometric_left (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞){c k:ℤ}(hk:k ≤ c)(S:Finset ℤ)
    (ha:∀j,a j≤B*halfGeom^dyadicDistance j c):
    ∑j∈S.filter (fun j=>j < k),a j≤2*B*halfGeom^dyadicDistance k c:=by
  have h:=dyadic_low_sum a S k (B*halfGeom^dyadicDistance k c) (fun j hj=>by
    refine (ha j).trans ?_
    rw [distance_low hk,distance_low (hj.le.trans hk),show (c-j).toNat=(c-k).toNat+(k-j-1).toNat+1 by omega,pow_add,pow_add,mul_assoc]
    have hh:halfGeom^((c-k).toNat+(k-j-1).toNat)*halfGeom^1≤halfGeom^((c-k).toNat+(k-j-1).toNat):=mul_le_of_le_one_right' (by simpa using halfGeom_le_one)
    rw [pow_add] at hh
    exact (show B*(halfGeom^((c-k).toNat)*(halfGeom^((k-j-1).toNat)*halfGeom^1))≤B*halfGeom^((c-k).toNat)*halfGeom^((k-j-1).toNat) by
      calc
        _=B*(halfGeom^((c-k).toNat)*halfGeom^((k-j-1).toNat)*halfGeom^1):=by ring
        _≤B*(halfGeom^((c-k).toNat)*halfGeom^((k-j-1).toNat)):=mul_le_mul_left' hh B
        _=_:=by ring))
  exact h.trans_eq (by ring)

/-- Cumulative frequency split, with arbitrary holes in the finite scale
set. Each boundary error decays around its true frequency center. -/
theorem centered_geometric_boundary (a:ℤ→ℝ≥0∞)(B:ℝ≥0∞)(c k:ℤ)(S:Finset ℤ)
    (p q:ℝ≥0∞)(hp:p≤1)(hq:q≤1)
    (hPL:k ≤ c→p≤2*halfGeom^(2*dyadicDistance k c))
    (hQR:c ≤ k→q≤2*halfGeom^(2*dyadicDistance k c))
    (ha:∀j,a j≤B*halfGeom^dyadicDistance j c):
    p*(∑j∈S.filter (fun j=>k ≤ j),a j)+q*(∑j∈S.filter (fun j=>j < k),a j)≤
      10*B*halfGeom^dyadicDistance k c:=by
  let d:=dyadicDistance k c
  have hPow:halfGeom^(2*d)≤halfGeom^d:=halfGeom_pow_le (by omega)
  have hG:=centered_geometric_sum a B c S ha
  have hL:(∑j∈S.filter (fun j=>j < k),a j)≤4*B:=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hG
  have hR:(∑j∈S.filter (fun j=>k ≤ j),a j)≤4*B:=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hG
  by_cases hk:k ≤ c
  · have hL2:=centered_geometric_left a B hk S ha
    calc
      _≤(2*halfGeom^(2*d))*(4*B)+1*(2*B*halfGeom^d):=add_le_add (mul_le_mul' (hPL hk) hR) (mul_le_mul' hq hL2)
      _≤(2*halfGeom^d)*(4*B)+1*(2*B*halfGeom^d):=add_le_add_right (mul_le_mul_right' (mul_le_mul_left' hPow _) _) _
      _=_:=by ring
  · have hk':c ≤ k:=le_of_lt (lt_of_not_ge hk)
    have hR2:=centered_geometric_right a B hk' S ha
    calc
      _≤1*(2*B*halfGeom^d)+(2*halfGeom^(2*d))*(4*B):=add_le_add (mul_le_mul' hp hR2) (mul_le_mul' (hQR hk') hL)
      _≤1*(2*B*halfGeom^d)+(2*halfGeom^d)*(4*B):=add_le_add_left (mul_le_mul_right' (mul_le_mul_left' hPow _) _) _
      _=_:=by ring
end
end R324
