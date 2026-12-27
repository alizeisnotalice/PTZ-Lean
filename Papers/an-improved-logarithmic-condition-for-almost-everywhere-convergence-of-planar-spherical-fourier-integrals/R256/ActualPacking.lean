import R256.ActualDyadicMesh

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

variable {H : Type*} [NormedAddCommGroup H]

/-- Disjoint mesh intervals can all be included, without splitting any of them,
in one actual increasing finite partition. -/
theorem interval_packing_sum (F : ℝ → ℝ) (hF : ∀ x≥0, 0≤F x) (m : ℕ → H)
    (I : Finset (ℕ × ℕ)) (hI : ∀ a ∈ I, a.1 < a.2)
    (hd : (↑I : Set (ℕ × ℕ)).Pairwise
      (fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1)) :
    ∃ n : ℕ, ∃ π : Fin (n+1) → ℕ, StrictMono π ∧
      (∑ a ∈ I, F ‖m a.2 - m a.1‖) ≤ ∑ j : Fin n, F (increment m π j) := by
  classical
  by_cases hn : I.Nonempty
  swap
  · refine ⟨0,fun _ => 0,?_,?_⟩
    · intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      change i.val<j.val at hij
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp
  let S := I.image Prod.fst ∪ I.image Prod.snd
  have hstart (a : ℕ×ℕ) (ha : a ∈ I) : a.1 ∈ S := by
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hend (a : ℕ×ℕ) (ha : a ∈ I) : a.2 ∈ S := by
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  have hcard : 2 ≤ S.card := by
    obtain ⟨a,ha⟩ := hn
    have hsub : ({a.1,a.2} : Finset ℕ) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hstart a ha
      · exact (Finset.mem_singleton.mp hz) ▸ hend a ha
    have hh := Finset.card_le_card hsub
    simpa [Finset.card_pair (ne_of_lt (hI a ha))] using hh
  let n := S.card - 1
  have hncard : S.card = n+1 := by omega
  let e := S.orderIsoOfFin hncard
  let π : Fin (n+1) → ℕ := fun i => (e i).val
  have hπ : StrictMono π := fun i j hij => e.strictMono hij
  have hval (j : Fin (n+1)) : π j ∈ S := (e j).property
  have no_between (a : ℕ×ℕ) (ha : a ∈ I) :
      ∀ z ∈ S, ¬(a.1 < z ∧ z < a.2) := by
    intro z hz hlt
    obtain hz' | hz' := Finset.mem_union.mp hz
    · obtain ⟨b,hb,hbz⟩ := Finset.mem_image.mp hz'
      have hab : a ≠ b := by intro hab; subst b; omega
      rcases hd ha hb hab with hh | hh
      · omega
      · have hb' := hI b hb
        omega
    · obtain ⟨b,hb,hbz⟩ := Finset.mem_image.mp hz'
      have hab : a ≠ b := by intro hab; subst b; omega
      rcases hd ha hb hab with hh | hh
      · have hb' := hI b hb
        omega
      · omega
  have interval_index (a : ℕ×ℕ) (ha : a ∈ I) :
      ∃ j : Fin n, π j.castSucc = a.1 ∧ π j.succ = a.2 := by
    let j := e.symm ⟨a.1,hstart a ha⟩
    let k := e.symm ⟨a.2,hend a ha⟩
    have hj : π j = a.1 := by simp [π,j]
    have hk : π k = a.2 := by simp [π,k]
    have hjk : j < k := hπ.lt_iff_lt.mp (by rw [hj,hk]; exact hI a ha)
    have hsucc : k.val = j.val+1 := by
      have hjk' : j.val < k.val := hjk
      have hklt := k.isLt
      by_cases h : k.val = j.val+1
      · exact h
      · have hval_lt : j.val+1 < k.val := by omega
        let l : Fin (n+1) := ⟨j.val+1,by omega⟩
        have hjl : j < l := by change j.val < j.val+1; omega
        have hlk : l < k := hval_lt
        exact (no_between a ha (π l) (hval l) ⟨by simpa [hj] using hπ hjl,by simpa [hk] using hπ hlk⟩).elim
    let l : Fin n := ⟨j.val, by have := k.isLt; omega⟩
    refine ⟨l, ?_, ?_⟩
    · rw [show l.castSucc = j from Fin.ext rfl,hj]
    · rw [show l.succ = k from Fin.ext hsucc.symm,hk]
  let q : {a // a ∈ I} → Fin n := fun a => Classical.choose (interval_index a.1 a.2)
  have hq (a : {a // a ∈ I}) : π (q a).castSucc = a.1.1 ∧ π (q a).succ = a.1.2 :=
    Classical.choose_spec (interval_index a.1 a.2)
  have hqin : Function.Injective q := by
    intro a b hab
    apply Subtype.ext
    exact Prod.ext ((hq a).1.symm.trans (by rw [hab]; exact (hq b).1))
      ((hq a).2.symm.trans (by rw [hab]; exact (hq b).2))
  let w : Fin n → ℝ := fun j => F ‖m (π j.succ) - m (π j.castSucc)‖
  have hsum : ∑ a ∈ I, F ‖m a.2 - m a.1‖ ≤ ∑ j, w j := by
    rw [← Finset.sum_attach]
    calc ∑ a ∈ I.attach, F ‖m a.1.2 - m a.1.1‖
        = ∑ a ∈ I.attach, w (q a) := Finset.sum_congr rfl (fun a _ => by simp [w,(hq a).1,(hq a).2])
      _ = ∑ j ∈ I.attach.image q, w j := by rw [Finset.sum_image (fun a _ b _ h => hqin h)]
      _ ≤ ∑ j, w j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
          hF _ (norm_nonneg _)
  exact ⟨n,π,hπ,hsum⟩

theorem interval_packing_variation (r : ℝ) (hr : 0 < r) (m : ℕ → H)
    (I : Finset (ℕ × ℕ)) (hI : ∀ a ∈ I, a.1 < a.2)
    (hd : (↑I : Set (ℕ × ℕ)).Pairwise
      (fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1)) :
    ENNReal.ofReal ((∑ a ∈ I, ‖m a.2 - m a.1‖ ^ r) ^ (1/r)) ≤ variationR r m := by
  obtain ⟨n,π,hπ,hsum⟩ := interval_packing_sum (fun z=>z^r)
    (fun z hz => Real.rpow_nonneg hz _) m I hI hd
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (Finset.sum_nonneg (fun a _ => Real.rpow_nonneg (norm_nonneg _) _)) hsum (one_div_pos.mpr hr).le)) ?_
  exact rPartition_le_variationR r m π hπ

end R256.Actual
