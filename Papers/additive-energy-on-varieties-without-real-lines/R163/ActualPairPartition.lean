import R163.ActualPartition

namespace R163.Actual
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable


def projectedCrossLabels {k:ℕ} (S U:Set (RealCoords k)) (v:RealCoords k) :
    Set (Set (RealCoords k)×Set (RealCoords k)) :=
  (fun y=>(connectedComponentIn U y,connectedComponentIn U (y-v))) '' (S∩U∩{y|y-v∈U})

/-- The proof's actual partition transfer. The continuous map and open
set U will be the real projection and complement of the partition
polynomial zero locus. Cell balance and real component bounds are genuine
geometric inputs rather than assumed additive energy inequalities. -/
theorem actual_pair_partition_transfer {n k : ℕ}
    (V : Set (RealCoords n)) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆V)
    (π : RealCoords n →ₗ[ℝ] RealCoords k)
    (U : Set (RealCoords k)) (B : ℕ) {L K : ℝ}
    (hB : ∀ y, (A.filter (fun x => π x=y)).card≤B)
    (hbalance : ∀ z∈U, (((A.image π).filter (fun y => y∈connectedComponentIn U z)).card:ℝ)≤L)
    (hcross : ∀ t : RealCoords n, t≠0 →
      (projectedCrossLabels (π '' (V∩{x|x-t∈V})) U (π t)).Finite ∧
        ((projectedCrossLabels (π '' (V∩{x|x-t∈V})) U (π t)).ncard:ℝ)≤K) :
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
  let T:=(I ×ˢ I).filter (fun p=>0<diffCount (cell p.1) (cell p.2) t)
  let f:=fun p:ℕ×ℕ=>(label p.1,label p.2)
  let S:=projectedCrossLabels (π '' (V∩{x|x-t∈V})) U (π t)
  have hf_in : ∀ p∈T,f p∈S := by
    intro p hp
    obtain ⟨hpI,hpos⟩:=Finset.mem_filter.mp hp
    unfold diffCount at hpos
    obtain ⟨⟨x,y⟩,hxy⟩:=Finset.card_pos.mp hpos
    obtain ⟨hpMem,hxy⟩:=Finset.mem_filter.mp hxy
    obtain ⟨hx,hy⟩:=Finset.mem_product.mp hpMem
    obtain ⟨hxA,hxU,hxL⟩:=Finset.mem_filter.mp hx
    obtain ⟨hyA,hyU,hyL⟩:=Finset.mem_filter.mp hy
    have hyx:x-t=y:=by rw [←hxy];abel
    have hπyx:π x-π t=π y:=by rw [←map_sub,hyx]
    refine ⟨π x,⟨⟨?_,hxU⟩,?_⟩,?_⟩
    · refine ⟨x,⟨hA hxA,?_⟩,rfl⟩
      change x-t∈V
      rw [hyx]
      exact hA hyA
    · change π x-π t∈U
      rwa [hπyx]
    · change (connectedComponentIn U (π x),connectedComponentIn U (π x-π t))=_
      rw [hπyx,hxL,hyL]
  have hinj2: Set.InjOn f (T:Set (ℕ×ℕ)) := by
    intro p hp q hq he
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hq' := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    exact Prod.ext (hinj hp'.1 hq'.1 (congrArg Prod.fst he)) (hinj hp'.2 hq'.2 (congrArg Prod.snd he))
  have hh:T.card≤hf.toFinset.card := Finset.card_le_card_of_injOn f (fun p hp=>hf.mem_toFinset.mpr (hf_in p hp)) hinj2
  rw [←Set.ncard_eq_toFinset_card _ hf] at hh
  exact (by exact_mod_cast hh: (T.card:ℝ)≤(S.ncard:ℝ)).trans hK

end R163.Actual
