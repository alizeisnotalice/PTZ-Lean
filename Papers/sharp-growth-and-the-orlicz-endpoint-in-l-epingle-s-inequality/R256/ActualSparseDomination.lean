import R256.ActualSparseStops

/-! Exact finite-horizon pathwise sparse domination for the recursively
constructed actual stopping nodes, including the zero-event rule and all
crossing overshoots. The probability sparsity remains a separate receiver. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]

def sparseNodeMass (m : ℕ→H) (F : ℕ→ℝ) (K : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), if sparseStop m F K N j≤N then F (sparseStop m F K N j) else 0

/-- Actual finite-horizon pathwise sparse bound, with only the ordinary
pointwise norm and zero-persistence conditions on the input process. -/
theorem actual_sparseDomination_path (m : ℕ→H) (F : ℕ→ℝ) (hF : ∀ n,0≤F n)
    (hMF : ∀ n,‖m n‖≤F n) {K : ℝ} (hK : 1≤K) (N : ℕ)
    (hzero : ∀ s≤N,F s=0→∀ j∈Icc s N,F j=0) :
    discreteIntervalLux orliczPsi m 0 N≤ENNReal.ofReal ((2*K+1)*sparseNodeMass m F K N) := by
  let σ := sparseStop m F K N
  have hex : ∃ j,N<σ j := ⟨N+1,by rw [show σ (N+1)=N+1 from sparseStop_sentinel _ _ _ _]; omega⟩
  let j := Nat.find hex
  have hj : N<σ j := Nat.find_spec hex
  have hj_le : j≤N+1 := Nat.find_min' hex (by rw [show σ (N+1)=N+1 from sparseStop_sentinel _ _ _ _]; omega)
  have hjpos : 0<j := by
    by_contra! hh
    have he : j=0 := by omega
    rw [he,show σ 0=0 from rfl] at hj
    omega
  let k := j-1
  have hjk : k+1=j := by dsimp [k]; omega
  have hkN : k≤N := by omega
  have hactive (i : ℕ) (hi : i≤k) : σ i≤N := by
    by_contra! H
    exact (not_lt_of_ge (Nat.find_min' hex H)) (show i<j by omega)
  let s : Fin (k+1)→ℕ := fun i=>σ i.val
  have hs : StrictMono s := Fin.strictMono_iff_lt_succ.mpr (fun i=>
    sparseStop_succ_gt_of_active _ _ _ _ _ (hactive i.val (Nat.le_of_lt i.isLt)))
  have hsN (i : Fin (k+1)) : s i≤N := hactive i.val (Nat.le_of_lt_succ i.isLt)
  have hs0 : s 0=0 := rfl
  have hpre (i : Fin k) :
      discreteIntervalLux orliczPsi m (s i.castSucc) (s i.succ-1)≤ENNReal.ofReal (K*F (s i.castSucc)) ∧
        F (s i.succ-1)≤K*F (s i.castSucc) := by
    have hstrict := hs (Fin.castSucc_lt_succ i)
    have hsn : s i.castSucc≤s i.succ-1 := by omega
    have htN : s i.succ-1≤N := (Nat.sub_le _ _).trans (hsN i.succ)
    have hnext : sparseNext m F K N (s i.castSucc)=s i.succ := rfl
    have ht : s i.succ-1<sparseNext m F K N (s i.castSucc) := by rw [hnext]; omega
    exact sparse_next_prebound m F hF hMF hK (hzero _ (hsN _)) hsn htN ht
  have hlast : discreteIntervalLux orliczPsi m (s (Fin.last k)) N≤ENNReal.ofReal (K*F (s (Fin.last k))) := by
    have hnext : sparseNext m F K N (s (Fin.last k))=σ j := by
      change σ (k+1)=σ j
      rw [hjk]
    exact (sparse_next_prebound m F hF hMF hK (hzero _ (hsN _)) (hsN _) le_rfl (by rw [hnext]; exact hj)).1
  have hmain := actual_sparse_path_bound m F hF hMF (zero_le_one.trans hK) s hs hs0
    (hsN _) (fun i=>(hpre i).1) (fun i=>(hpre i).2) hlast
  have hsum : (∑ i : Fin (k+1),F (s i))≤sparseNodeMass m F K N := by
    change (∑ i : Fin (k+1),F (σ i.val))≤_
    rw [Fin.sum_univ_eq_sum_range (fun i=>F (σ i)) (k+1)]
    let G := fun i=>if σ i≤N then F (σ i) else 0
    have he : (∑ i ∈ Finset.range (k+1),F (σ i))=∑ i ∈ Finset.range (k+1),G i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [G,hactive i (by have H := Finset.mem_range.mp hi; omega)]
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi=>Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (by omega : k+1≤N+1))) (fun i hi hn=>by
        unfold G; split_ifs; exact hF _; exact le_rfl)
  exact hmain.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum (by positivity)))

/-- The actual infinite discrete variation is the increasing supremum of
its true finite-horizon variations. No model path decomposition. -/
theorem actual_variationLux_eq_iSup_interval (Φ : ℝ→ℝ) (m : ℕ→H) :
    variationLux Φ m=⨆ N : ℕ,discreteIntervalLux Φ m 0 N := by
  apply le_antisymm
  · unfold variationLux
    refine iSup_le (fun n=>iSup_le (fun π=>?_))
    split_ifs with hπ
    · have hI (i : Fin (n+1)) : π i∈Icc (0:ℕ) (π (Fin.last n)) :=
        ⟨Nat.zero_le _,hπ.monotone (Fin.le_last i)⟩
      apply le_iSup_of_le (π (Fin.last n))
      unfold discreteIntervalLux
      exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos ⟨hπ,hI⟩]))
    · exact bot_le
  · refine iSup_le (fun N=>?_)
    unfold discreteIntervalLux variationLux
    refine iSup_le (fun n=>iSup_le (fun π=>?_))
    split_ifs with hπ
    · exact le_iSup_of_le n (le_iSup_of_le π (by rw [if_pos hπ.1]))
    · exact bot_le

end
end R256.Actual
