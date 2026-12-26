import AcuteSets.ArrowGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace AcuteSets
open Set Metric
open scoped InnerProductSpace Pointwise BigOperators
variable {d : ℕ} {S : Finset (Point d)}

/-- Actual support function, equal to the maximum when attained. -/
def supportValue (C : Set (Point d)) (u : Point d) : ℝ :=
  sSup ((fun x => ⟪u,x⟫_ℝ) '' C)

theorem supportValue_eq {C : Set (Point d)} {u x : Point d} {h : ℝ}
    (hx : x∈C) (he : ⟪u,x⟫_ℝ=h) (hu : ∀ y∈C, ⟪u,y⟫_ℝ≤h) :
    supportValue C u=h := by
  have hh : h∈(fun y => ⟪u,y⟫_ℝ) '' C := ⟨x,hx,he⟩
  have hub : ∀ a∈(fun y => ⟪u,y⟫_ℝ) '' C, a≤h := by
    rintro a ⟨y,hy,rfl⟩; exact hu y hy
  exact le_antisymm (csSup_le ⟨h,hh⟩ hub) (le_csSup ⟨h,hub⟩ hh)

theorem secondBody_neg {W : Point d ≃L[ℝ] Point d} {lam : ℝ} {x : Point d}
    (hx : x∈secondBody W lam S) : -x∈secondBody W lam S := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨-y,D_neg hy,map_neg _ _⟩

/-- The literal support value and reflected support value of the unit
normal from an original nonzero displacement. -/
theorem unit_support_both (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point d))) {p q : Point d}
    (hp : p∈S) (hq : q∈S) (hn : p≠q) :
    let w := q-p
    let n := ‖W w‖
    let u := n⁻¹ • W w
    let h := lam*‖w‖^2/(2*n)
    supportValue (secondBody W lam S) u = h ∧
      supportValue (secondBody W lam S) (-u) = h := by
  dsimp only
  let w := q-p
  let n := ‖W w‖
  let u := n⁻¹ • W w
  let h := lam*‖w‖^2/(2*n)
  let z := secondMap W lam ((1/2:ℝ) • w)
  change supportValue (secondBody W lam S) u=h ∧
    supportValue (secondBody W lam S) (-u)=h
  have hn0 : 0<n := norm_pos_iff.mpr (W_sub_ne_zero W hn)
  have hs := second_support W hlam hS hp hq hn
  have he : ⟪u,z⟫_ℝ=h := by
    change ⟪n⁻¹ • W w,secondMap W lam ((1/2:ℝ) • w)⟫_ℝ=lam*‖w‖^2/(2*n)
    rw [real_inner_smul_left,hs.2.2.2]
    field_simp [hn0.ne'] <;> ring <;> simp
  have hub (y : Point d) (hy : y∈secondBody W lam S) : ⟪u,y⟫_ℝ≤h := by
    change ⟪n⁻¹ • W w,y⟫_ℝ≤lam*‖w‖^2/(2*n)
    rw [real_inner_smul_left,show lam*‖w‖^2/(2*n)=n⁻¹*(lam*‖w‖^2/2) by
      field_simp [hn0.ne'] <;> ring <;> simp]
    exact mul_le_mul_of_nonneg_left (hs.1 y hy) (inv_nonneg.mpr hn0.le)
  refine ⟨supportValue_eq hs.2.2.1 he hub,?_⟩
  apply supportValue_eq (secondBody_neg hs.2.2.1)
  · rwa [inner_neg_left,inner_neg_right,neg_neg]
  · intro y hy
    rw [inner_neg_left,←inner_neg_right]
    exact hub (-y) (secondBody_neg hy)

/-- Literal support-function formulation of the height portion of Lemma 4.1. -/
theorem arrow_height_literal (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point d))) {x p q : Point d}
    (hx : x∉secondBody W lam S) (ha : HasArrow W lam S x p q) :
    let w := q-p
    let ω := ‖W w‖⁻¹ • W w
    let C := secondBody W lam S
    let y := x-secondMap W lam w
    let ell := ⟪ω,x⟫_ℝ-supportValue C ω
    ‖ω‖=1 ∧ ell=supportValue C (-ω)+⟪ω,y⟫_ℝ ∧
      infDist y (frontier C) ≤ ell ∧ ell ≤ infDist x C := by
  have h := arrow_height W hlam hS hx ha
  have hsup := unit_support_both W hlam hS ha.1 ha.2.1 (arrow_noloop W hx ha)
  dsimp only at h hsup ⊢
  rw [hsup.1,hsup.2]
  exact h

/-- The actual finite collection of all arrows, with endpoints in S. -/
def arrows (W : Point d ≃L[ℝ] Point d) (lam : ℝ) (S : Finset (Point d)) (x : Point d) :
    Finset (Point d × Point d) := by
  classical
  exact (S.product S).filter fun e => HasArrow W lam S x e.1 e.2

theorem mem_arrows_iff {W : Point d ≃L[ℝ] Point d} {lam : ℝ} {x : Point d}
    {e : Point d × Point d} : e∈arrows W lam S x ↔ HasArrow W lam S x e.1 e.2 := by
  classical
  rw [arrows,Finset.mem_filter]
  exact ⟨fun h=>h.2,fun h=>⟨Finset.mem_product.mpr ⟨h.1,h.2.1⟩,h⟩⟩

/-- Distinct arrows have disjoint endpoint pairs: the original literal
finite directed matching condition. -/
theorem arrows_pairwise_endpoints (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point d))) {x : Point d} (hx : x∉secondBody W lam S) :
    (arrows W lam S x : Set (Point d × Point d)).PairwiseDisjoint
      (fun e => ({e.1,e.2}:Finset (Point d))) := by
  classical
  intro e he f hf hef
  have h1 := mem_arrows_iff.mp he
  have h2 := mem_arrows_iff.mp hf
  change Disjoint ({e.1,e.2}:Finset (Point d)) ({f.1,f.2}:Finset (Point d))
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
  rcases hp with hpe|hpe <;> rcases hq with hpf|hpf
  · have heq : e.1=f.1 := hpe.symm.trans hpf
    have hf' : HasArrow W lam S x e.1 f.2 := heq.symm ▸ h2
    exact hef (Prod.ext heq (arrow_sameSource W hlam hS h1 hf'))
  · have heq : f.2=e.1 := hpf.symm.trans hpe
    have hf' : HasArrow W lam S x f.1 e.1 := heq ▸ h2
    exact arrow_noConsecutive W hlam hS hx hf' h1
  · have heq : e.2=f.1 := hpe.symm.trans hpf
    have hf' : HasArrow W lam S x e.2 f.2 := heq.symm ▸ h2
    exact arrow_noConsecutive W hlam hS hx h1 hf'
  · have heq : e.2=f.2 := hpe.symm.trans hpf
    have hf' : HasArrow W lam S x f.1 e.2 := heq.symm ▸ h2
    exact hef (Prod.ext (arrow_sameTarget W hlam hS h1 hf') heq)

theorem arrows_card_bound (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point d))) {x : Point d} (hx : x∉secondBody W lam S) :
    2*(arrows W lam S x).card ≤ S.card := by
  classical
  let E := arrows W lam S x
  let U := E.biUnion fun e => ({e.1,e.2}:Finset (Point d))
  have hsub : U⊆S := by
    intro p hp
    obtain ⟨e,he,hp⟩ := Finset.mem_biUnion.mp hp
    have ha := mem_arrows_iff.mp he
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact ha.1
    · exact ha.2.1
  have hcard : U.card=2*E.card := by
    rw [Finset.card_biUnion (arrows_pairwise_endpoints W hlam hS hx)]
    calc
      ∑ e∈E, ({e.1,e.2}:Finset (Point d)).card = ∑ _e∈E, 2 := by
        apply Finset.sum_congr rfl
        intro e he
        exact Finset.card_pair (arrow_noloop W hx (mem_arrows_iff.mp he))
      _ = 2*E.card := by simp [Nat.mul_comm]
  rw [←hcard]
  exact Finset.card_le_card hsub

end AcuteSets
