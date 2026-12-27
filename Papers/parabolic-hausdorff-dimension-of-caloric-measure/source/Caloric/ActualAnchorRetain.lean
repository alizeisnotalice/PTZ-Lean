import Caloric.ActualAnchorWindowCount

/-! Draft literal deterministic window selection. No clock
stationarity is needed for this part of Lemma 5. -/
noncomputable section
namespace Caloric.Actual
open Set Finset Real

theorem anchor_start_interval (onset : ℤ→ℝ)
    (hsep : ∀ i j : ℤ,i<j→26≤onset j-onset i) :
    ∃ a : ℝ,1≤a ∧ a+1≤5 ∧ Disjoint (Icc a (a+1)) (clockOpenWindows 1 onset) := by
  by_cases h : Disjoint (Icc (1:ℝ) 2) (clockOpenWindows 1 onset)
  · exact ⟨1,by norm_num,by norm_num,by norm_num; exact h⟩
  · refine ⟨4,by norm_num,by norm_num,?_⟩
    rw [Set.disjoint_left] at h ⊢
    push_neg at h
    obtain ⟨u,hu,huO⟩ := h
    intro w hw hwO
    obtain ⟨i,hi⟩ := mem_iUnion.mp huO
    obtain ⟨j,hj⟩ := mem_iUnion.mp hwO
    have hi' : 0<onset i ∧ onset i<2 := by
      change onset i<u ∧ u<onset i+1 at hi
      constructor <;> linarith [hu.1,hu.2,hi.1,hi.2]
    have hj' : 3<onset j ∧ onset j<5 := by
      change onset j<w ∧ w<onset j+1 at hj
      constructor <;> linarith [hw.1,hw.2,hj.1,hj.2]
    rcases lt_trichotomy i j with hij|he|hji
    · linarith [hsep i j hij,hi'.1,hj'.2]
    · subst j;linarith [hi'.2,hj'.1]
    · linarith [hsep j i hji,hi'.2,hj'.1]

/-- For any even subdivision 2K with K≥16, a literal collection of
K noncontaminated closed child intervals exists. The count covers
arbitrary phases and window endpoints are retained as in the paper. -/
theorem anchor_retain_children {K : ℕ} (hK : 16≤K) {a r : ℝ} (hr : 0<r)
    (onset : ℤ→ℝ) (hsep : ∀ i j : ℤ,i<j→26*r≤onset j-onset i) :
    ∃ e : Fin K↪Fin (2*K),
      ∀ i,Disjoint (closedGridInterval a r (e i)) (clockOpenWindows r onset) := by
  classical
  let S := range (2*K) \ contaminatedCells a r (2*K) onset
  have hsub : contaminatedCells a r (2*K) onset ⊆ range (2*K) := filter_subset _ _
  have hBad := contaminatedCells_bound (a:=a) hr (by norm_num : (1:ℝ)≤26) (2*K) onset hsep
  have hBad' : (contaminatedCells a r (2*K) onset).card≤K := by
    have hk : (16:ℝ)≤K := by exact_mod_cast hK
    push_cast at hBad
    have hb : ((contaminatedCells a r (2*K) onset).card:ℝ)≤K := by linarith
    exact_mod_cast hb
  have hCard : K≤S.card := by
    unfold S
    rw [card_sdiff_of_subset hsub,card_range]
    omega
  obtain ⟨T,hTS,hT⟩ := exists_subset_card_eq hCard
  let f := T.orderEmbOfFin hT
  have hF (i : Fin K) : f i∈T := T.orderEmbOfFin_mem _ _
  have hR (i : Fin K) : f i<2*K := mem_range.mp (mem_sdiff.mp (hTS (hF i))).1
  let e : Fin K↪Fin (2*K) :=
    ⟨fun i=>⟨f i,hR i⟩,fun i j he=>f.injective (congrArg Fin.val he)⟩
  refine ⟨e,?_⟩
  intro i
  have hGood := (mem_sdiff.mp (hTS (hF i))).2
  rw [Set.disjoint_left]
  intro x hCell hWin
  obtain ⟨j,hj⟩ := mem_iUnion.mp hWin
  apply hGood
  exact mem_filter.mpr ⟨mem_range.mpr (hR i),⟨j,x,hCell,hj⟩⟩

end Caloric.Actual
