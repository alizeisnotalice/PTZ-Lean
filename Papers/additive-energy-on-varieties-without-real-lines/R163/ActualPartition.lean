import R163.ActualCells

namespace R163.Actual
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Exact cardinality transfer through a map with at most B preimages in the
finite input. No assumptions about separation or injectivity. -/
lemma card_le_mul_image_card {α β : Type*} [DecidableEq β]
    (A S : Finset α) (hS : S ⊆ A) (π : α→β) (B : ℕ)
    (hB : ∀ y, (A.filter (fun x => π x=y)).card≤B) :
    S.card ≤ B*(S.image π).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f:=π) (t:=S.image π)
    (fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩)]
  calc
    _ ≤ ∑ _y ∈ S.image π,B := by
      apply Finset.sum_le_sum
      intro y hy
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hS)).trans (hB y)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]; rfl

/-- The proof's actual partition transfer. The continuous map and open
set U will be the real projection and complement of the partition
polynomial zero locus. Cell balance and real component bounds are genuine
geometric inputs rather than assumed additive energy inequalities. -/
theorem actual_partition_transfer {n k : ℕ}
    (V : Set (RealCoords n)) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆V)
    (π : RealCoords n → RealCoords k) (hπ : Continuous π)
    (U : Set (RealCoords k)) (B : ℕ) {L K : ℝ}
    (hB : ∀ y, (A.filter (fun x => π x=y)).card≤B)
    (hbalance : ∀ z∈U, (((A.image π).filter (fun y => y∈connectedComponentIn U z)).card:ℝ)≤L)
    (hcross : ∀ t : RealCoords n, t≠0 →
      (componentsOf (doublyCut V π U t)).Finite ∧
        ((componentsOf (doublyCut V π U t)).ncard:ℝ)≤K) :
    ∃ (W : Finset (RealCoords n)) (I : Finset ℕ) (cell : ℕ→Finset (RealCoords n)),
      W=A.filter (fun x=>π x∉U) ∧ A=W∪I.biUnion cell ∧
      W⊆A ∧ (∀ i∈I,cell i⊆A) ∧ (I:Set ℕ).PairwiseDisjoint cell ∧
      (∀ i∈I,((cell i).card:ℝ)≤(B:ℝ)*L) ∧
      (∀ t : RealCoords n,t≠0 →
        (((I ×ˢ I).filter (fun p => 0<diffCount (cell p.1) (cell p.2) t)).card:ℝ)≤K) := by
  classical
  let Y := A.filter (fun x=>π x∈U)
  let J := Y.image (fun x => connectedComponentIn U (π x))
  let I := Finset.range J.card
  let label : ℕ→Set (RealCoords k) := fun i =>
    if hi : i<J.card then (J.equivFin.symm ⟨i,hi⟩).val else ∅
  let cell : ℕ→Finset (RealCoords n) := fun i =>
    A.filter (fun x => π x∈U ∧ connectedComponentIn U (π x)=label i)
  let W := A.filter (fun x=>π x∉U)
  have hlab : ∀ i∈I,label i∈J := by
    intro i hi
    have hh : i<J.card := Finset.mem_range.mp hi
    simp only [label,dif_pos hh]
    exact (J.equivFin.symm ⟨i,hh⟩).property
  have hinj : Set.InjOn label (I:Set ℕ) := by
    intro i hi j hj heq
    have hi' : i<J.card := Finset.mem_range.mp hi
    have hj' : j<J.card := Finset.mem_range.mp hj
    simp only [label,dif_pos hi',dif_pos hj'] at heq
    have hh : J.equivFin.symm ⟨i,hi'⟩=J.equivFin.symm ⟨j,hj'⟩ := Subtype.ext heq
    exact congrArg Fin.val (J.equivFin.symm.injective hh)
  have hcover : A=W∪I.biUnion cell := by
    ext x
    constructor
    · intro hx
      by_cases h : π x∈U
      · apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        have hj : connectedComponentIn U (π x)∈J :=
          Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩,rfl⟩
        let j := J.equivFin ⟨connectedComponentIn U (π x),hj⟩
        refine ⟨j.val,Finset.mem_range.mpr j.isLt,Finset.mem_filter.mpr ⟨hx,h,?_⟩⟩
        simp [label,j]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hw | hy
      · exact (Finset.mem_filter.mp hw).1
      · obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hy
        exact (Finset.mem_filter.mp hx).1
  have hdisj : (I:Set ℕ).PairwiseDisjoint cell := by
    intro i hi j hj hij
    rw [Function.onFun,Finset.disjoint_left]
    intro x hxi hxj
    exact hij (hinj hi hj ((Finset.mem_filter.mp hxi).2.2.symm.trans (Finset.mem_filter.mp hxj).2.2))
  have hsize : ∀ i∈I,((cell i).card:ℝ)≤(B:ℝ)*L := by
    intro i hi
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hlab i hi)
    have hxU : π x∈U := (Finset.mem_filter.mp hx).2
    have hsub : (cell i).image π ⊆ (A.image π).filter (fun y=>y∈connectedComponentIn U (π x)) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      have hh := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z,hh.1,rfl⟩,?_⟩
      rw [he,←hh.2.2]
      exact mem_connectedComponentIn hh.2.1
    have h1 : ((cell i).card:ℝ) ≤ (B:ℝ)*(((cell i).image π).card:ℝ) := by
      exact_mod_cast card_le_mul_image_card A (cell i) (Finset.filter_subset _ _) π B hB
    have h2 : (((cell i).image π).card:ℝ) ≤
        (((A.image π).filter (fun y=>y∈connectedComponentIn U (π x))).card:ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (hbalance _ hxU)) (by positivity))
  refine ⟨W,I,cell,rfl,hcover,Finset.filter_subset _ _,fun i hi => Finset.filter_subset _ _,hdisj,hsize,?_⟩
  intro t ht
  obtain ⟨hf,hK⟩ := hcross t ht
  have hs : ∀ i∈I,∀ x∈cell i,x∈V ∧ π x∈U ∧ connectedComponentIn U (π x)=label i :=
    fun i _ x hx => ⟨hA (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  exact (show (((I ×ˢ I).filter (fun p=>0<diffCount (cell p.1) (cell p.2) t)).card:ℝ)≤
    ((componentsOf (doublyCut V π U t)).ncard:ℝ) by
      exact_mod_cast crossing_le_components V π hπ U I cell label hinj hs t hf).trans hK

end R163.Actual
