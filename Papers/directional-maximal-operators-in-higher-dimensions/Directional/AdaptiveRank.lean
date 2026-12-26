import Mathlib

namespace Directional
open Set
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] ℝ

/-- Literal chart band, including physical nonzero denominator. -/
def band (h l : Form V) (η i : ℝ) (S : Set V) : Set V :=
  {u | u ∈ S ∧ h u ≠ 0 ∧ |l u / h u - i| ≤ η}

/-- Recursive full binary tree with a common denominator and a possibly
different real linear form at each internal vertex. -/
def HasTree (h : Form V) (η : ℝ) : ℕ → Set V → Prop
  | 0, S => ∃ u∈S, h u ≠ 0
  | n+1, S => ∃ l : Form V,
      HasTree h η n (band h l η 0 S) ∧
      HasTree h η n (band h l η 1 S)

theorem band_mono {S T : Set V} (h l : Form V) (η i : ℝ)
    (hST : S ⊆ T) : band h l η i S ⊆ band h l η i T :=
  fun _ hu => ⟨hST hu.1,hu.2⟩

theorem band_tol {S : Set V} (h l : Form V) (i : ℝ) {η θ : ℝ}
    (htt : η≤θ) : band h l η i S ⊆ band h l θ i S :=
  fun _ hu => ⟨hu.1,hu.2.1,hu.2.2.trans htt⟩

theorem HasTree.mono {h : Form V} {η : ℝ} {n : ℕ} {S T : Set V}
    (ht : HasTree h η n S) (hST : S ⊆ T) : HasTree h η n T := by
  induction n generalizing S T with
  | zero =>
    obtain ⟨u,hu,hne⟩ := ht
    exact ⟨u,hST hu,hne⟩
  | succ n ih =>
    obtain ⟨l,ha,hb⟩ := ht
    exact ⟨l,ih ha (band_mono h l η 0 hST),ih hb (band_mono h l η 1 hST)⟩

theorem HasTree.tolerance {h : Form V} {η θ : ℝ} {n : ℕ} {S : Set V}
    (ht : HasTree h η n S) (hη : η≤θ) : HasTree h θ n S := by
  induction n generalizing S with
  | zero => exact ht
  | succ n ih =>
    obtain ⟨l,ha,hb⟩ := ht
    exact ⟨l,(ih ha).mono (band_tol h l 0 hη),(ih hb).mono (band_tol h l 1 hη)⟩

theorem HasTree.pred {h : Form V} {η : ℝ} {n : ℕ} {S : Set V}
    (ht : HasTree h η (n+1) S) : HasTree h η n S := by
  obtain ⟨l,ha,hb⟩ := ht
  exact ha.mono (fun _ hu=>hu.1)

theorem HasTree.truncate {h : Form V} {η : ℝ} {n m : ℕ} {S : Set V}
    (ht : HasTree h η n S) (hm : m≤n) : HasTree h η m S := by
  induction n generalizing m with
  | zero =>
    have hm0 : m=0 := by omega
    simpa [hm0] using ht
  | succ n ih =>
    by_cases he : m=n+1
    · simpa [he] using ht
    · exact ih ht.pred (by omega)

theorem HasTree.finite_witness {h : Form V} {η : ℝ} {n : ℕ} {S : Set V}
    (ht : HasTree h η n S) :
    ∃ T : Finset V, (↑T : Set V)⊆S ∧ T.card≤2^n ∧ HasTree h η n (↑T) := by
  classical
  induction n generalizing S with
  | zero =>
    obtain ⟨u,hu,hn⟩:=ht
    exact ⟨{u},by simpa,by simp,⟨u,by simp,hn⟩⟩
  | succ n ih =>
    obtain ⟨l,ha,hb⟩:=ht
    obtain ⟨A,hA,hAc,hAt⟩:=ih ha
    obtain ⟨B,hB,hBc,hBt⟩:=ih hb
    refine ⟨A∪B,?_,?_,l,?_,?_⟩
    · intro u hu
      simp only [Finset.coe_union,mem_union] at hu
      exact hu.elim (fun h=> (hA h).1) (fun h=>(hB h).1)
    · rw [pow_succ]
      have hh:=Finset.card_union_le A B
      omega
    · apply hAt.mono
      intro u hu
      exact ⟨Finset.mem_union_left _ hu,(hA hu).2⟩
    · apply hBt.mono
      intro u hu
      exact ⟨Finset.mem_union_right _ hu,(hB hu).2⟩

theorem band_union (h l : Form V) (η i : ℝ) (S T : Set V) :
    band h l η i (S∪T)=band h l η i S ∪ band h l η i T := by
  ext u
  simp only [band,mem_setOf_eq,mem_union]
  tauto

/-- Sets with no eligible point can be removed from any actual tree. -/
theorem HasTree.remove_ineligible {h : Form V} {η : ℝ} {n : ℕ} {S T : Set V}
    (ht : HasTree h η n S) (hST : ∀ u∈S,h u≠0→u∈T) : HasTree h η n T := by
  induction n generalizing S T with
  | zero =>
    obtain ⟨u,hu,hn⟩:=ht
    exact ⟨u,hST u hu hn,hn⟩
  | succ n ih =>
    obtain ⟨l,ha,hb⟩:=ht
    refine ⟨l,ih ha ?_,ih hb ?_⟩ <;>
    exact fun u hu hn=>⟨hST u hu.1 hn,hu.2⟩

/-- Finite-depth inequality corresponding to w_h(S∪T)≤w_h(S)+w_h(T). -/
theorem tree_union_bound (h : Form V) (η : ℝ) (k l : ℕ) (S T : Set V)
    (hS : ¬HasTree h η k S) (hT : ¬HasTree h η l T) :
    ¬HasTree h η (k+l) (S∪T) := by
  induction q : k+l using Nat.strong_induction_on generalizing k l S T with
  | h q ih =>
    intro ht
    rw [←q] at ht
    by_cases hk:k=0
    · apply hT
      have heq:k+l=l:=by omega
      rw [heq] at ht
      apply ht.remove_ineligible
      intro u hu hn
      rw [hk] at hS
      exact hu.elim (fun hu=>False.elim (hS ⟨u,hu,hn⟩)) id
    by_cases hl:l=0
    · apply hS
      have heq:k+l=k:=by omega
      rw [heq] at ht
      apply ht.remove_ineligible
      intro u hu hn
      rw [hl] at hT
      exact hu.elim id (fun hu=>False.elim (hT ⟨u,hu,hn⟩))
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk
    obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hl
    rw [show (k+1)+(l+1)=k+(l+1)+1 by omega] at ht
    obtain ⟨g,h0,h1⟩:=ht
    simp only [band_union] at h0 h1
    have hn : ¬(HasTree h η k (band h g η 0 S) ∧ HasTree h η k (band h g η 1 S)) :=
      fun H=>hS ⟨g,H.1,H.2⟩
    have hT0:¬HasTree h η (l+1) (band h g η 0 T) := fun hh=>hT (hh.mono fun _ hu=>hu.1)
    have hT1:¬HasTree h η (l+1) (band h g η 1 T) := fun hh=>hT (hh.mono fun _ hu=>hu.1)
    by_cases hs0:HasTree h η k (band h g η 0 S)
    · exact ih (k+(l+1)) (by omega) k (l+1) (band h g η 1 S) (band h g η 1 T)
        (fun H=>hn ⟨hs0,H⟩) hT1 rfl h1
    · exact ih (k+(l+1)) (by omega) k (l+1) (band h g η 0 S) (band h g η 0 T)
        hs0 hT0 rfl h0

end
end Directional
