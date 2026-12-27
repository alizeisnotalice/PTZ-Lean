import R256.ActualPacking
import R256.ActualGaussianTree

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

def intervalContains (a b : ℕ×ℕ) : Prop := b.1 ≤ a.1 ∧ a.2 ≤ b.2
instance (a b : ℕ×ℕ) : Decidable (intervalContains a b) := by
  unfold intervalContains; infer_instance

theorem meshSpan_disjoint_order {N : ℕ} {a b : ℕ×ℕ}
    (ha : a.1<a.2) (hb : b.1<b.2) (haN : a.2≤N) (hbN : b.2≤N)
    (hd : Disjoint (meshSpan N a.1 a.2) (meshSpan N b.1 b.2)) :
    a.2 ≤ b.1 ∨ b.2 ≤ a.1 := by
  by_contra! h
  let z := max a.1 b.1
  have hzA : z < a.2 := max_lt ha h.1
  have hzB : z < b.2 := max_lt h.2 hb
  let i : Fin N := ⟨z,hzA.trans_le haN⟩
  exact Finset.disjoint_left.mp hd (show i ∈ meshSpan N a.1 a.2 from mem_meshSpan.mpr ⟨le_max_left ..,hzA⟩)
    (show i ∈ meshSpan N b.1 b.2 from mem_meshSpan.mpr ⟨le_max_right ..,hzB⟩)

theorem meshSpan_subset_contained {N : ℕ} {a b : ℕ×ℕ}
    (ha : a.1<a.2) (haN : a.2≤N)
    (hsub : meshSpan N a.1 a.2 ⊆ meshSpan N b.1 b.2) :
    intervalContains a b := by
  let i : Fin N := ⟨a.1,ha.trans_le haN⟩
  let j : Fin N := ⟨a.2-1,by omega⟩
  have hi := mem_meshSpan.mp (hsub (show i ∈ meshSpan N a.1 a.2 from mem_meshSpan.mpr ⟨le_rfl,ha⟩))
  have hj := mem_meshSpan.mp (hsub (show j ∈ meshSpan N a.1 a.2 from mem_meshSpan.mpr ⟨by change a.1 ≤ a.2-1; omega,by change a.2-1<a.2; omega⟩))
  change b.1≤a.1 ∧ a.2≤b.2
  have hj' := hj.2
  change a.2-1<b.2 at hj'
  exact ⟨hi.1,by omega⟩

noncomputable def goodPairs (J : ℕ) (u : ℝ) (x : GSpace (2^J)) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin (2^J) × Fin (J+1))).filter
    (fun z => u < |blockZ J z.1 z.2.val x|)).image
    (fun z => (dyadStart z.1.val z.2.val,dyadEnd z.1.val z.2.val))

theorem goodPair_data {J : ℕ} {u : ℝ} {x : GSpace (2^J)} {a : ℕ×ℕ}
    (ha : a ∈ goodPairs J u x) :
    ∃ i : Fin (2^J), ∃ k : ℕ, k≤J ∧ a=(dyadStart i.val k,dyadEnd i.val k) ∧
      u < |blockZ J i k x| := by
  obtain ⟨⟨i,k⟩,h,hEq⟩ := Finset.mem_image.mp ha
  exact ⟨i,k.val,by omega,hEq.symm,(Finset.mem_filter.mp h).2⟩

theorem goodPair_bounds {J : ℕ} {u : ℝ} {x : GSpace (2^J)} {a : ℕ×ℕ}
    (ha : a ∈ goodPairs J u x) : a.1<a.2 ∧ a.2≤2^J := by
  obtain ⟨i,k,hk,rfl,_⟩ := goodPair_data ha
  exact ⟨by change dyadStart i.val k < dyadStart i.val k + 2^k; exact Nat.lt_add_of_pos_right (by positivity),dyad_end_le hk i.isLt⟩

theorem goodPair_laminar {J : ℕ} {u : ℝ} {x : GSpace (2^J)} {a b : ℕ×ℕ}
    (ha : a ∈ goodPairs J u x) (hb : b ∈ goodPairs J u x) :
    (a.2 ≤ b.1 ∨ b.2 ≤ a.1) ∨ intervalContains a b ∨ intervalContains b a := by
  have hba := goodPair_bounds ha
  have hbb := goodPair_bounds hb
  obtain ⟨i,k,hk,rfl,_⟩ := goodPair_data ha
  obtain ⟨j,l,hl,rfl,_⟩ := goodPair_data hb
  rcases le_total k l with h | h
  · rcases dyad_laminar J i j h with hd | hsub
    · exact Or.inl (meshSpan_disjoint_order hba.1 hbb.1 hba.2 hbb.2 hd)
    · exact Or.inr (Or.inl (meshSpan_subset_contained hba.1 hba.2 hsub))
  · rcases dyad_laminar J j i h with hd | hsub
    · exact Or.inl (meshSpan_disjoint_order hba.1 hbb.1 hba.2 hbb.2 hd.symm)
    · exact Or.inr (Or.inr (meshSpan_subset_contained hbb.1 hbb.2 hsub))

noncomputable def maximalGood (J : ℕ) (u : ℝ) (x : GSpace (2^J)) : Finset (ℕ×ℕ) :=
  (goodPairs J u x).filter (fun a => ∀ b ∈ goodPairs J u x, intervalContains a b → a=b)

theorem maximal_good_contains {J : ℕ} {u : ℝ} {x : GSpace (2^J)} {a : ℕ×ℕ}
    (ha : a ∈ goodPairs J u x) :
    ∃ b ∈ maximalGood J u x, intervalContains a b := by
  let C := (goodPairs J u x).filter (fun b => intervalContains a b)
  have hC : C.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,le_rfl,le_rfl⟩⟩
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image C (fun z => z.2-z.1) hC
  have hbg := (Finset.mem_filter.mp hb).1
  have hcontain := (Finset.mem_filter.mp hb).2
  refine ⟨b,Finset.mem_filter.mpr ⟨hbg,?_⟩,hcontain⟩
  intro c hc hbc
  have hac : intervalContains a c := ⟨hbc.1.trans hcontain.1,hcontain.2.trans hbc.2⟩
  have hlen := hmax c (Finset.mem_filter.mpr ⟨hc,hac⟩)
  have hbounds := goodPair_bounds hbg
  apply Prod.ext <;> unfold intervalContains at * <;> omega

theorem maximal_good_disjoint (J : ℕ) (u : ℝ) (x : GSpace (2^J)) :
    (↑(maximalGood J u x) : Set (ℕ×ℕ)).Pairwise
      (fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1) := by
  intro a ha b hb hab
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  rcases goodPair_laminar ha'.1 hb'.1 with h | h | h
  · exact h
  · exact (hab (ha'.2 b hb'.1 h)).elim
  · exact (hab (hb'.2 a ha'.1 h).symm).elim

noncomputable def goodLeaves (J : ℕ) (u : ℝ) (x : GSpace (2^J)) : Finset (Fin (2^J)) :=
  Finset.univ.filter (fun i => ∃ k : Fin (J+1), u < |blockZ J i k.val x|)

theorem goodLeaves_card_le (J : ℕ) (u : ℝ) (x : GSpace (2^J)) :
    (goodLeaves J u x).card ≤ ∑ a ∈ maximalGood J u x, (a.2-a.1) := by
  let T := (maximalGood J u x).biUnion (fun a => meshSpan (2^J) a.1 a.2)
  have hsub : goodLeaves J u x ⊆ T := by
    intro i hi
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hi).2
    let a := (dyadStart i.val k.val,dyadEnd i.val k.val)
    have ha : a ∈ goodPairs J u x := Finset.mem_image.mpr
      ⟨(i,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,rfl⟩
    obtain ⟨b,hb,hcont⟩ := maximal_good_contains ha
    refine Finset.mem_biUnion.mpr ⟨b,hb,mem_meshSpan.mpr ?_⟩
    exact ⟨hcont.1.trans (dyad_start_le ..), (lt_dyad_end ..).trans_le hcont.2⟩
  refine (Finset.card_le_card hsub).trans ?_
  have h := Finset.card_biUnion_le (s := maximalGood J u x)
    (t := fun a => meshSpan (2^J) a.1 a.2)
  calc T.card ≤ ∑ a ∈ maximalGood J u x, (meshSpan (2^J) a.1 a.2).card := h
    _ = ∑ a ∈ maximalGood J u x, (a.2-a.1) := Finset.sum_congr rfl (fun a ha =>
      meshSpan_card (goodPair_bounds (Finset.mem_filter.mp ha).1).2)

end R256.Actual
