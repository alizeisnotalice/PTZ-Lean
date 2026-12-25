import R407.ActualNoncommutativeCore
import R407.LocalOverlap
import R407.TreeExpansion

/-! Actual reduced-word balls and expansion, rather than prescribed cardinalities. -/
namespace R407
open FreeGroup Finset
noncomputable section

abbrev Letter := Fin 2 × Bool
def flipLetter (a : Letter) : Letter := (a.1,!a.2)
def letter (a : Letter) : FreeRankTwo := FreeGroup.mk [a]

lemma flipLetter_flip (a : Letter) : flipLetter (flipLetter a) = a := by
  rcases a with ⟨a,b⟩
  cases b <;> rfl

lemma letter_inv (a : Letter) : (letter a)⁻¹ = letter (flipLetter a) := by
  rcases a with ⟨a,b⟩
  cases b <;> rfl

lemma toWord_letter (a : Letter) : (letter a).toWord = [a] := by
  simp [letter,FreeGroup.toWord_mk,FreeGroup.reduce_singleton]

def goodLetter (a : Letter) (u : FreeRankTwo) : Prop :=
  u.toWord.head? ≠ some (flipLetter a)

instance (a : Letter) (u : FreeRankTwo) : Decidable (goodLetter a u) := by
  unfold goodLetter
  infer_instance

lemma goodLetter_iff (a : Letter) (u : FreeRankTwo) :
    goodLetter a u ↔ (letter a*u).toWord = a::u.toWord := by
  rw [FreeGroup.toWord_mul,toWord_letter]
  simp only [List.singleton_append,FreeGroup.reduce.cons,FreeGroup.reduce_toWord]
  unfold goodLetter
  cases h : u.toWord with
  | nil => simp
  | cons b l =>
    rcases a with ⟨a,e⟩
    rcases b with ⟨b,f⟩
    cases e <;> cases f <;> by_cases hab : a=b <;> simp_all [flipLetter] <;>
      first | exact Ne.symm hab | (intro hh; have := congrArg List.length hh; simp at this; omega)

lemma goodLetter_norm {a : Letter} {u : FreeRankTwo} (h : goodLetter a u) :
    (letter a*u).norm = u.norm+1 := by
  simp only [FreeGroup.norm,(goodLetter_iff a u).mp h,List.length_cons]

lemma norm_letter (a : Letter) : (letter a).norm = 1 := by
  simp [FreeGroup.norm,toWord_letter]

def children (u : FreeRankTwo) : Finset FreeRankTwo :=
  (Finset.univ.filter (fun a : Letter => goodLetter a u)).image (fun a => letter a*u)

lemma mem_children {u v : FreeRankTwo} :
    v ∈ children u ↔ ∃ a : Letter, goodLetter a u ∧ letter a*u=v := by
  simp [children]

lemma children_card (u : FreeRankTwo) :
    (children u).card = if u=1 then 4 else 3 := by
  unfold children
  rw [Finset.card_image_of_injective]
  · by_cases hu : u=1
    · subst u
      simp [goodLetter,toWord_one,Fintype.card_prod]
    · obtain ⟨b,l,hl⟩ : ∃ b l, u.toWord=b::l := by
        cases h : u.toWord with
        | nil => exact (hu (toWord_eq_nil_iff.mp h)).elim
        | cons b l => exact ⟨b,l,rfl⟩
      have hf : Finset.univ.filter (fun a : Letter => goodLetter a u) =
          (Finset.univ : Finset Letter).erase (flipLetter b) := by
        ext a
        simp [goodLetter,hl]
        constructor
        · intro h he
          subst a
          exact h (flipLetter_flip b).symm
        · intro h he
          apply h
          rw [he,flipLetter_flip]
      rw [hf,Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [hu,Fintype.card_prod]
  · intro a b hab
    have he := mul_right_cancel hab
    have hw := congrArg FreeGroup.toWord he
    simpa [toWord_letter] using hw

lemma child_parent_unique {u v w : FreeRankTwo}
    (hu : w ∈ children u) (hv : w ∈ children v) : u=v := by
  obtain ⟨a,ha,hwa⟩ := mem_children.mp hu
  obtain ⟨b,hb,hwb⟩ := mem_children.mp hv
  have he : a::u.toWord=b::v.toWord := by
    rw [← (goodLetter_iff a u).mp ha,← (goodLetter_iff b v).mp hb,hwa,hwb]
  exact FreeGroup.toWord_injective (List.cons.inj he).2

lemma child_norm {u w : FreeRankTwo} (hw : w∈children u) :
    w.norm=u.norm+1 := by
  obtain ⟨a,ha,rfl⟩ := mem_children.mp hw
  exact goodLetter_norm ha

lemma parent_exists {w : FreeRankTwo} (hw : w≠1) :
    ∃ u, w∈children u := by
  have hw' : w.toWord≠[] := fun h => hw (toWord_eq_nil_iff.mp h)
  cases h : w.toWord with
  | nil => exact (hw' h).elim
  | cons a l =>
    have hr : FreeGroup.reduce l=l := by
      have he := FreeGroup.reduce_toWord w
      rw [h,FreeGroup.reduce.cons] at he
      cases hh : FreeGroup.reduce l with
      | nil =>
        rw [hh] at he
        simp at he
        simp [← he]
      | cons b L =>
        rw [hh] at he
        simp only [List.casesOn] at he
        split_ifs at he with hc
        · have hlen : L.length + 1 ≤ l.length := by
            simpa [hh] using (FreeGroup.reduce.red (L:=l)).length_le
          have hh' := congrArg List.length he
          simp at hh'
          omega
        · exact (List.cons.inj he).2
    let u := FreeGroup.mk l
    have hu : u.toWord=l := by simp [u,FreeGroup.toWord_mk,hr]
    have ht : (letter a*u).toWord=w.toWord := by
      simp [FreeGroup.toWord_mul,toWord_letter,hu,← h,FreeGroup.reduce_toWord]
    refine ⟨u,mem_children.mpr ⟨a,?_,FreeGroup.toWord_injective ht⟩⟩
    apply (goodLetter_iff a u).mpr
    rw [ht,h,hu]

def allChildren (U : Finset FreeRankTwo) := U.biUnion children

lemma mem_allChildren {U : Finset FreeRankTwo} {w : FreeRankTwo} :
    w∈allChildren U ↔ ∃ u∈U,w∈children u := by
  simp [allChildren]

lemma allChildren_card (U : Finset FreeRankTwo) :
    (allChildren U).card = 3*U.card+(if 1∈U then 1 else 0) := by
  unfold allChildren
  rw [Finset.card_biUnion]
  · simp_rw [children_card]
    have h : (fun u : FreeRankTwo => if u=1 then (4:ℕ) else 3) =
        fun u => 3+if u=1 then 1 else 0 := by
      funext u
      split_ifs <;> omega
    rw [h,Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq',mul_comm]
  · intro u hu v hv huv
    change Disjoint (children u) (children v)
    rw [Finset.disjoint_left]
    intro w hw h'
    exact huv (child_parent_unique hw h')

def closedNeighbors (U : Finset FreeRankTwo) :=
  U ∪ (U.biUnion (fun u => Finset.univ.image (fun a : Letter => letter a*u)))

lemma mem_closedNeighbors {U : Finset FreeRankTwo} {w : FreeRankTwo} :
    w∈closedNeighbors U ↔ w∈U ∨ ∃ u∈U,∃ a : Letter,letter a*u=w := by
  simp [closedNeighbors]

lemma allChildren_subset_neighbors (U : Finset FreeRankTwo) :
    allChildren U ⊆ closedNeighbors U := by
  intro w hw
  obtain ⟨u,hu,hc⟩ := mem_allChildren.mp hw
  obtain ⟨a,_,rfl⟩ := mem_children.mp hc
  exact mem_closedNeighbors.mpr (Or.inr ⟨u,hu,a,rfl⟩)

lemma parent_mem_neighbors {U : Finset FreeRankTwo} {u w : FreeRankTwo}
    (hw : w∈U) (h : w∈children u) : u∈closedNeighbors U := by
  obtain ⟨a,ha,he⟩ := mem_children.mp h
  refine mem_closedNeighbors.mpr (Or.inr ⟨w,hw,flipLetter a,?_⟩)
  rw [← he,← letter_inv,← mul_assoc,inv_mul_cancel,one_mul]

/-- Actual free-rank-two tree expansion by the left-child orientation. -/
theorem closedNeighbors_card (U : Finset FreeRankTwo) (hU : U.Nonempty) :
    3*U.card+2 ≤ (closedNeighbors U).card := by
  have hsub := allChildren_subset_neighbors U
  by_cases h1 : 1∈U
  · have hnot : (1:FreeRankTwo) ∉ allChildren U := by
      intro hw
      obtain ⟨u,hu,hc⟩ := mem_allChildren.mp hw
      have := child_norm hc
      simp at this
    have hi : insert 1 (allChildren U) ⊆ closedNeighbors U := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact mem_closedNeighbors.mpr (Or.inl h1)
      · exact hsub hw
    have hcard := Finset.card_le_card hi
    rw [Finset.card_insert_of_notMem hnot,allChildren_card,if_pos h1] at hcard
    omega
  · obtain ⟨w,hw,hm⟩ := Finset.exists_min_image U FreeGroup.norm hU
    have hw1 : w≠1 := fun he => h1 (he ▸ hw)
    obtain ⟨u,hu⟩ := parent_exists hw1
    have hnorm := child_norm hu
    have hnot (x : FreeRankTwo) (hx : x.norm≤w.norm) : x∉allChildren U := by
      intro h
      obtain ⟨v,hv,hc⟩ := mem_allChildren.mp h
      have h' := child_norm hc
      have h'' := hm v hv
      omega
    have hw' := hnot w le_rfl
    have hu' := hnot u (by omega)
    have huw : u≠w := by
      intro he
      rw [he] at hnorm
      omega
    have hi : insert u (insert w (allChildren U)) ⊆ closedNeighbors U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact parent_mem_neighbors hw hu
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_closedNeighbors.mpr (Or.inl hw)
      · exact hsub hx
    have hcard := Finset.card_le_card hi
    rw [Finset.card_insert_of_notMem (by simp [huw,hu']),Finset.card_insert_of_notMem hw',
      allChildren_card,if_neg h1] at hcard
    omega

end
end R407
