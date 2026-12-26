import R339.FrostmanTreeCore
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma coverCost_union_disjoint {D:ℕ}(q:ℝ≥0∞){T U:Set (Node D)}(h:Disjoint T U):
    coverCost q (T∪U)=coverCost q T+coverCost q U:=by
  have H:=coverCost_union_inter q T U
  rw [Set.disjoint_iff_inter_eq_empty.mp h,coverCost_empty,add_zero] at H
  exact H
lemma capacity_outer_approx {D:ℕ}(q:ℝ≥0∞){E:Set (Paths D)}{a:ℝ≥0∞}(h:capacity q E<a):
    ∃U:Set (Paths D),IsOpen U∧E⊆U∧capacity q U<a:=by
  obtain ⟨T,hT,hcost⟩:=capacity_exists_cover q h
  exact ⟨coverSet T,coverSet_open T,hT,(capacity_le_coverCost q le_rfl).trans_lt hcost⟩

def intersectionCover {D:ℕ}(T U:Set (Node D)):Set (Node D):=
  ((T∪U)\minimalCover (T∪U))∪(T∩U)
lemma intersectionCover_covers {D:ℕ}(T U:Set (Node D)):
    coverSet T∩coverSet U⊆coverSet (intersectionCover T U):=by
  intro ω hω
  obtain ⟨u,hu⟩:=mem_iUnion.mp hω.1
  obtain ⟨huT,huω⟩:=mem_iUnion.mp hu
  obtain ⟨v,hv⟩:=mem_iUnion.mp hω.2
  obtain ⟨hvU,hvω⟩:=mem_iUnion.mp hv
  by_cases hL:u.1≤v.1
  · have hA:=ancestor_of_common huω hvω hL
    refine mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨?_ ,hvω⟩⟩
    by_cases he:u.1=v.1
    · exact Or.inr ⟨ancestor_eq_of_len hA he ▸ huT,hvU⟩
    · refine Or.inl ⟨Or.inr hvU,?_⟩
      intro hvM
      exact hvM.2 ⟨u,Or.inl huT,hA,lt_of_le_of_ne hL he⟩
  · have hA:=ancestor_of_common hvω huω (le_of_not_ge hL)
    refine mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨?_ ,huω⟩⟩
    refine Or.inl ⟨Or.inl huT,?_⟩
    intro huM
    exact huM.2 ⟨v,Or.inr hvU,hA,lt_of_not_ge hL⟩

lemma coverCost_submodular {D:ℕ}(q:ℝ≥0∞)(T U:Set (Node D)):
    coverCost q (minimalCover (T∪U)) + coverCost q (intersectionCover T U)≤
      coverCost q T+coverCost q U:=by
  unfold coverCost
  rw [←ENNReal.tsum_add,←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro v
  have hM:=minimalCover_subset (T∪U) (a:=v)
  by_cases ht:v∈T <;> by_cases hu:v∈U <;> by_cases hm:v∈minimalCover (T∪U)
  all_goals simp [intersectionCover,ht,hu,hm] at hM ⊢

/-- Genuine strongly subadditive cylinder content. No assumptions on
the sets (including analyticity or measurability) are needed. -/
theorem capacity_strong_subadditive {D:ℕ}(q:ℝ≥0∞)(E F:Set (Paths D)):
    capacity q (E∪F)+capacity q (E∩F)≤capacity q E+capacity q F:=by
  have hAux:∀T:Set (Node D),E⊆coverSet T→∀U:Set (Node D),F⊆coverSet U→
    capacity q (E∪F)+capacity q (E∩F)≤coverCost q T+coverCost q U:=by
    intro T hT U hU
    have h1:E∪F⊆coverSet (minimalCover (T∪U)):=by
      rw [minimalCover_cover,coverSet_union]
      exact union_subset_union hT hU
    have h2:E∩F⊆coverSet (intersectionCover T U):=(inter_subset_inter hT hU).trans (intersectionCover_covers T U)
    exact (add_le_add (capacity_le_coverCost q h1) (capacity_le_coverCost q h2)).trans (coverCost_submodular q T U)
  have hInner:∀T:Set (Node D),E⊆coverSet T→capacity q (E∪F)+capacity q (E∩F) ≤ coverCost q T+capacity q F:=by
    intro T hT
    change capacity q (E∪F)+capacity q (E∩F)≤coverCost q T+(⨅ (U:Set (Node D)) (_:F⊆coverSet U),coverCost q U)
    -- expose only the right-hand infima
    simp_rw [ENNReal.add_iInf]
    exact le_iInf fun U=>le_iInf fun hU=>hAux T hT U hU
  rw [add_comm (capacity q E) (capacity q F)]
  -- asymmetric infimum separation
  change capacity q (E∪F)+capacity q (E∩F)≤capacity q F+(⨅ (T:Set (Node D)) (_:E⊆coverSet T),coverCost q T)
  simp_rw [ENNReal.add_iInf]
  exact le_iInf fun T=>le_iInf fun hT=>by simpa [add_comm] using hInner T hT
end
end R339.Frostman
