import R506.FringeCaps
import R506.Deletion
open Set MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace PTZ.R506
variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => Phase d

def capGroup (R h:ℝ) (u:ι → κ → V) (i:ι) : Set V := ⋃ a, cap R h (u i a)
def selectedBody (R h:ℝ) (u:ι → κ → V) (s:Signs ι) : Set V :=
  cutBody R h (fun p : {p:ι×κ // s p.1 = true} => u p.val.1 p.val.2)

theorem group_subset (R h:ℝ) (u:ι → κ → V) (i:ι) :
    capGroup R h u i ⊆ Metric.closedBall 0 R :=
  iUnion_subset fun _ => inter_subset_left

theorem group_measurable (R h:ℝ) (u:ι → κ → V) (i:ι) : MeasurableSet (capGroup R h u i) :=
  MeasurableSet.iUnion fun _ => cap_measurable _ _ _

theorem disjoint_groups (R h:ℝ) (u:ι → κ → V)
    (hd: ∀ p q:ι×κ, p≠q → Disjoint (cap R h (u p.1 p.2)) (cap R h (u q.1 q.2))) :
    Pairwise (fun i j => Disjoint (capGroup R h u i) (capGroup R h u j)) := by
  intro i j hij
  simp only [capGroup, Set.disjoint_iUnion_left,Set.disjoint_iUnion_right]
  intro b a
  exact hd (i,a) (j,b) (fun hc=>hij (congrArg Prod.fst hc))

theorem selected_eq_diff (R h:ℝ) (u:ι → κ → V) (s:Signs ι) :
    selectedBody R h u s = Metric.closedBall 0 R \ ⋃ i, if s i then capGroup R h u i else ∅ := by
  classical
  ext z
  constructor
  · rintro ⟨hz,hcut⟩
    refine ⟨hz,?_⟩
    rintro ⟨_,⟨i,rfl⟩,hi⟩
    change z ∈ (if s i then capGroup R h u i else ∅) at hi
    by_cases hs:s i = true
    · rw [if_pos hs] at hi
      obtain ⟨a,ha⟩ := mem_iUnion.mp hi
      have hh : ⟪u i a,z⟫_ℝ ≤ R-h := (mem_iInter.mp hcut) ⟨(i,a),hs⟩
      have hlt : R-h < ⟪u i a,z⟫_ℝ := ha.2
      exact (not_lt_of_ge hh) hlt
    · simpa [hs] using hi
  · rintro ⟨hz,hn⟩
    refine ⟨hz,mem_iInter.mpr ?_⟩
    rintro ⟨⟨i,a⟩,hs⟩
    change ⟪u i a,z⟫_ℝ ≤ R-h
    apply le_of_not_gt
    intro hc
    apply hn
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change s i = true at hs
    rw [if_pos hs]
    exact mem_iUnion.mpr ⟨a,⟨hz,hc⟩⟩

theorem integral_selected [DecidableEq ι] (R h:ℝ) (u:ι → κ → V) (s:Signs ι)
    (hd : Pairwise (fun i j => Disjoint (capGroup R h u i) (capGroup R h u j)))
    (g:V→ℝ) (hg:IntegrableOn g (Metric.closedBall 0 R)) :
    (∫ z in selectedBody R h u s, g z) =
     afterDeletion (∫ z in Metric.closedBall 0 R, g z) (fun i=>∫ z in capGroup R h u i, g z) s := by
  classical
  let F (i:ι) := if s i then capGroup R h u i else ∅
  have hs (i:ι) : F i ⊆ capGroup R h u i := by dsimp [F]; split <;> simp
  have hm (i:ι) : MeasurableSet (F i) := by dsimp [F]; split <;> simp [group_measurable]
  have hsub (i:ι) : F i ⊆ Metric.closedBall 0 R := (hs i).trans (group_subset _ _ _ _)
  have hf := integral_fintype_iUnion hm (fun i j hij => (hd hij).mono (hs i) (hs j))
    (fun i => hg.mono_set (hsub i))
  rw [selected_eq_diff,integral_diff (MeasurableSet.iUnion hm) hg (iUnion_subset hsub),hf,afterDeletion]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [F,del,h]
end PTZ.R506
