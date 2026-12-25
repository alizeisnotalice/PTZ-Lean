import R411.ActualDirectional
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- Unique intersection of d labelled affine hyperplanes. All
multiplicities remain explicitly in the weight product. Degenerate
tuples that do not have a unique common point are excluded. -/
def chanVertexPoint {d : ℕ} {H : Type} (a : H→DVec d) (c : H→ℝ) (g : Fin d→H) :
    Option (DVec d) :=
  if h : ∃! x : DVec d,∀ j, c (g j)+inner ℝ (a (g j)) x=0 then
    some (Classical.choose h.exists) else none

def chanVertexWeight {d : ℕ} {H : Type} [Fintype H] (a : H→DVec d) (c : H→ℝ)
    (C : Set (DVec d)) (w : H→ℝ) : ℝ :=
  ∑ g : Fin d→H,if ∃ x∈interior C,chanVertexPoint a c g=some x then ∏ j,w (g j) else 0

lemma chanVertexWeight_nonneg {d : ℕ} {H : Type} [Fintype H] (a : H→DVec d) (c : H→ℝ)
    (C : Set (DVec d)) (w : H→ℝ) (hw : ∀ h,0≤w h) : 0≤chanVertexWeight a c C w := by
  unfold chanVertexWeight
  apply Finset.sum_nonneg
  intro g hg
  split_ifs
  · exact Finset.prod_nonneg (fun j _=>hw _)
  · exact le_rfl

/-- Exact finite weighted vertex count budget over all disjoint cell
interiors. The factor W^d includes the ordered multiplicities of every
d-tuple, so neither generic arrangement nor probabilistic assumptions
are needed. -/
theorem chanVertexWeight_sum_le {d : ℕ} {H I : Type} [Fintype H]
    (a : H→DVec d) (c : H→ℝ) (C : I→Set (DVec d)) (s : Finset I)
    (hC : ∀ i∈s,∀ j∈s,i≠j→Disjoint (interior (C i)) (interior (C j)))
    (w : H→ℝ) (hw : ∀ h,0≤w h) :
    (∑ i∈s,chanVertexWeight a c (C i) w)≤(∑ h,w h)^d := by
  unfold chanVertexWeight
  rw [Finset.sum_comm]
  have hTuple (g : Fin d→H) :
      (∑ i∈s,if ∃ x∈interior (C i),chanVertexPoint a c g=some x then ∏ j,w (g j) else 0)≤
        ∏ j,w (g j) := by
    by_cases he : ∃ i∈s,∃ x∈interior (C i),chanVertexPoint a c g=some x
    · obtain ⟨i,hi,x,hx,hp⟩:=he
      have hZero (j : I) (hj : j∈s) (hne : j≠i) :
          ¬∃ z∈interior (C j),chanVertexPoint a c g=some z := by
        rintro ⟨z,hz,he⟩
        rw [hp] at he
        have hEq := Option.some.inj he
        subst z
        exact Set.disjoint_left.mp (hC j hj i hi hne) hz hx
      rw [← Finset.sum_erase_add _ _ hi]
      have H : (∑ j∈s.erase i,if ∃ z∈interior (C j),chanVertexPoint a c g=some z then ∏ l,w (g l) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [if_neg (hZero j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)]
      rw [H,zero_add,if_pos ⟨x,hx,hp⟩]
    · have H : (∑ i∈s,if ∃ z∈interior (C i),chanVertexPoint a c g=some z then ∏ j,w (g j) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [if_neg (fun h=>he ⟨i,hi,h⟩)]
      rw [H]
      exact Finset.prod_nonneg (fun j _=>hw _)
  refine (Finset.sum_le_sum (fun g _=>hTuple g)).trans_eq ?_
  have H := Finset.sum_pow' (Finset.univ : Finset H) w d
  simpa using H.symm

end
end R411
