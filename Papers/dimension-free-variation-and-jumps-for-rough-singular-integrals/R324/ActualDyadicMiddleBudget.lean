import R324.ActualDyadicDecaySummation
namespace R324
open Finset Set Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

lemma dyadic_low_sum (a:ℤ→ℝ≥0∞)(S:Finset ℤ)(k:ℤ)(A:ℝ≥0∞)
    (hL:∀j,j<k→a j≤A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat)):
    ∑j∈S.filter (fun j=>j<k),a j≤2*A:=by
  let b:ℤ→ℝ≥0∞:=fun j=>if j<k then a j else 0
  have h:=dyadic_two_tail_sum b (S.filter (fun j=>j<k)) k A 0 0
    (fun j hj=>by simpa [b,hj] using hL j hj)
    (fun j hj=>by simp [b,not_lt_of_ge hj])
  have he:∑j∈S.filter (fun j=>j<k),b j=∑j∈S.filter (fun j=>j<k),a j:=
    Finset.sum_congr rfl (fun j hj=>by simp [b,(Finset.mem_filter.mp hj).2])
  rw [he,zero_mul,add_zero] at h
  exact h

lemma dyadic_high_sum (a:ℤ→ℝ≥0∞)(S:Finset ℤ)(k:ℤ)(A q:ℝ≥0∞)
    (hR:∀j,k≤j→a j≤A*q^((j-k).toNat)):
    ∑j∈S.filter (fun j=>¬j<k),a j≤A*(1-q)⁻¹:=by
  let b:ℤ→ℝ≥0∞:=fun j=>if k≤j then a j else 0
  have h:=dyadic_two_tail_sum b (S.filter (fun j=>¬j<k)) k 0 A q
    (fun j hj=>by simp [b,not_le_of_gt hj])
    (fun j hj=>by simpa [b,hj] using hR j hj)
  have he:∑j∈S.filter (fun j=>¬j<k),b j=∑j∈S.filter (fun j=>¬j<k),a j:=
    Finset.sum_congr rfl (fun j hj=>by simp [b,le_of_not_gt (Finset.mem_filter.mp hj).2])
  rw [he,mul_zero,zero_add] at h
  exact h

/-- Exact low / finite middle / high decomposition. Every unit of
logarithmic scale width is charged once, regardless of actual finite
sample set. -/
theorem dyadic_middle_budget (a:ℤ→ℝ≥0∞)(S:Finset ℤ)(k:ℤ)(H:ℕ)(A q:ℝ≥0∞)
    (hL:∀j,j<k→a j≤A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat))
    (hM:∀j,k≤j→j<k+(H:ℤ)→a j≤A)
    (hR:∀j,k+(H:ℤ)≤j→a j≤A*q^((j-k-(H:ℤ)).toNat)):
    ∑j∈S,a j≤2*A+(H:ℝ≥0∞)*A+A*(1-q)⁻¹:=by
  let L:=S.filter (fun j=>j<k)
  let T:=S.filter (fun j=>¬j<k)
  let M:=T.filter (fun j=>j<k+(H:ℤ))
  let R:=T.filter (fun j=>¬j<k+(H:ℤ))
  have h1:(∑j∈L,a j)+(∑j∈T,a j)=∑j∈S,a j:=Finset.sum_filter_add_sum_filter_not S _ a
  have h2:(∑j∈M,a j)+(∑j∈R,a j)=∑j∈T,a j:=Finset.sum_filter_add_sum_filter_not T _ a
  have hL1:(∑j∈L,a j)≤2*A:=dyadic_low_sum a S k A hL
  have hR1:(∑j∈R,a j)≤A*(1-q)⁻¹:=dyadic_high_sum a T (k+H) A q
    (fun j hj=>by simpa only [sub_sub] using hR j hj)
  have hMC:M.card≤H:=by
    have hSub:M⊆Finset.Ico k (k+(H:ℤ)):=by
      intro j hj
      exact Finset.mem_Ico.mpr ⟨le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2,(Finset.mem_filter.mp hj).2⟩
    exact (Finset.card_le_card hSub).trans_eq (by rw [Int.card_Ico];omega)
  have hM1:(∑j∈M,a j)≤(H:ℝ≥0∞)*A:=by
    refine (Finset.sum_le_sum (g:=fun _=>A) (fun j hj=>
      hM j (le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2) (Finset.mem_filter.mp hj).2)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_right' (by exact_mod_cast hMC) _
  rw [←h1,←h2,←add_assoc]
  exact add_le_add (add_le_add hL1 hM1) hR1
end
end R324
