import AcuteSets.PackingVolume
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.NormedSpace.RieszLemma

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise
variable {d : ℕ} {S : Finset (Point d)}

/-- Work with the original finite acute set and its actual coordinate
equivalence W into the covariance coordinates. In those coordinates M is
W⁻ᵀW⁻¹. The map A=lamW⁻ᵀ sends the original set to the second coordinates,
and equals T W where T=lamM. This avoids pretending that W preserves acuteness. -/
def secondMap (W : Point d ≃L[ℝ] Point d) (lam : ℝ) : Point d →L[ℝ] Point d :=
  lam • ContinuousLinearMap.adjoint W.symm.toContinuousLinearMap

def secondBody (W : Point d ≃L[ℝ] Point d) (lam : ℝ) (S : Finset (Point d)) :
    Set (Point d) := secondMap W lam '' differenceBody S

theorem secondMap_pair (W : Point d ≃L[ℝ] Point d) (lam : ℝ) (w z : Point d) :
    ⟪W w,secondMap W lam z⟫_ℝ=lam*⟪w,z⟫_ℝ := by
  rw [secondMap,ContinuousLinearMap.smul_apply,real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  simp

theorem secondBody_compact (W : Point d ≃L[ℝ] Point d) (lam : ℝ) :
    IsCompact (secondBody W lam S) := (D_compact (S:=S)).image (secondMap W lam).continuous

/-- On the actual image body the normal W(q-p) supports precisely at half
the translate displacement. Both inequalities and equality are derived
from the original acute set, for arbitrary invertible W and positive lam. -/
theorem second_support (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point d))) {p q : Point d}
    (hp : p∈S) (hq : q∈S) (hpq : p≠q) :
    (∀ z∈secondBody W lam S, ⟪W (q-p),z⟫_ℝ≤lam*‖q-p‖^2/2) ∧
    (∀ z∈secondBody W lam S, - (lam*‖q-p‖^2/2)≤⟪W (q-p),z⟫_ℝ) ∧
    secondMap W lam ((1/2:ℝ) • (q-p))∈secondBody W lam S ∧
    ⟪W (q-p),secondMap W lam ((1/2:ℝ) • (q-p))⟫_ℝ=lam*‖q-p‖^2/2 := by
  obtain ⟨hu,hmem,he⟩ := D_support hS hp hq hpq
  refine ⟨?_,?_,mem_image_of_mem _ hmem,?_⟩
  · rintro z ⟨x,hx,rfl⟩
    rw [secondMap_pair]
    linarith [mul_le_mul_of_nonneg_left (hu x hx) hlam.le]
  · rintro z ⟨x,hx,rfl⟩
    rw [secondMap_pair]
    have h := mul_le_mul_of_nonneg_left (hu (-x) (D_neg hx)) hlam.le
    rw [inner_neg_right] at h
    linarith
  · rw [secondMap_pair,he]; ring

theorem W_sub_ne_zero (W : Point d ≃L[ℝ] Point d) {p q : Point d} (hpq : p≠q) :
    W (q-p)≠0 := by
  intro h
  have he : q-p=0 := W.injective (h.trans (map_zero W).symm)
  exact hpq (sub_eq_zero.mp he).symm

/-- For the image body no two interior points have a translate
displacement between two distinct vertices. -/
theorem second_no_diff (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point d))) {p q a b : Point d}
    (hp : p∈S) (hq : q∈S) (hpq : p≠q)
    (ha : a∈interior (secondBody W lam S)) (hb : b∈interior (secondBody W lam S)) :
    a-b≠secondMap W lam (q-p) := by
  intro he
  have hs := second_support W hlam hS hp hq hpq
  have hu := strict_inside_upper (W_sub_ne_zero W hpq) hs.1 ha
  have hl := hs.2.1 b (interior_subset hb)
  have eq := congrArg (fun z => ⟪W (q-p),z⟫_ℝ) he
  change ⟪W (q-p),a-b⟫_ℝ=⟪W (q-p),secondMap W lam (q-p)⟫_ℝ at eq
  rw [inner_sub_right,secondMap_pair,real_inner_self_eq_norm_sq] at eq
  linarith

/-- Arrows are the literal displacement condition at an exterior endpoint,
indexed by original vertices. -/
def HasArrow (W : Point d ≃L[ℝ] Point d) (lam : ℝ)
    (S : Finset (Point d)) (x p q : Point d) : Prop :=
    p∈S ∧ q∈S ∧ x-secondMap W lam (q-p)∈interior (secondBody W lam S)

theorem arrow_noloop (W : Point d ≃L[ℝ] Point d) {lam : ℝ} {x p q : Point d}
    (hx : x∉secondBody W lam S) (ha : HasArrow W lam S x p q) : p≠q := by
  intro he; subst q
  exact hx (interior_subset (by simpa using ha.2.2))

theorem arrow_sameSource (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point d))) {x p q z : Point d}
    (h1 : HasArrow W lam S x p q) (h2 : HasArrow W lam S x p z) : q=z := by
  by_contra hn
  have h := second_no_diff W hlam hS h1.2.1 h2.2.1 hn h1.2.2 h2.2.2
  apply h
  rw [map_sub, map_sub, map_sub]
  abel

theorem arrow_sameTarget (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point d))) {x p q z : Point d}
    (h1 : HasArrow W lam S x p q) (h2 : HasArrow W lam S x z q) : p=z := by
  by_contra hn
  have h := second_no_diff W hlam hS h2.1 h1.1 (Ne.symm hn) h1.2.2 h2.2.2
  apply h
  rw [map_sub,map_sub,map_sub]
  abel

/-- Consecutive arrows are impossible, including a two-cycle. This uses
the actual acute support at the common vertex, not just the translates'
pairwise disjointness. -/
theorem arrow_noConsecutive (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point d))) {x p q z : Point d}
    (hx : x∉secondBody W lam S) (h1 : HasArrow W lam S x p q)
    (h2 : HasArrow W lam S x q z) : False := by
  have hn := arrow_noloop W hx h1
  have hs := second_support W hlam hS h1.1 h1.2.1 hn
  have hu := strict_inside_upper (W_sub_ne_zero W hn) hs.1 h2.2.2
  have hl := hs.2.1 _ (interior_subset h1.2.2)
  have hv : ⟪q-p,z-q⟫_ℝ≤0 := by
    rw [inner_sub_right]
    linarith [(vertex_range hS h1.1 h1.2.1 h2.2.1 hn).2]
  have hle := mul_nonpos_of_nonneg_of_nonpos hlam.le hv
  rw [inner_sub_right,secondMap_pair] at hu hl
  rw [real_inner_self_eq_norm_sq] at hl
  linarith

/-- Exact directed-matching portion of Lemma 4.1 in original labels.
The distance-height statement is treated separately. -/
theorem arrows_directed_matching (W : Point d ≃L[ℝ] Point d) {lam : ℝ}
    (hlam : 0<lam) (hS : IsAcute (S : Set (Point d))) {x : Point d}
    (hx : x∉secondBody W lam S) :
    (∀ p q, HasArrow W lam S x p q → p≠q) ∧
    (∀ p q z, HasArrow W lam S x p q → HasArrow W lam S x p z → q=z) ∧
    (∀ p q z, HasArrow W lam S x p q → HasArrow W lam S x z q → p=z) ∧
    (∀ p q z, HasArrow W lam S x p q → ¬HasArrow W lam S x q z) := by
  exact ⟨fun p q => arrow_noloop W hx,
    fun p q z => arrow_sameSource W hlam hS,
    fun p q z => arrow_sameTarget W hlam hS,
    fun p q z h1 h2 => arrow_noConsecutive W hlam hS hx h1 h2⟩

/-- Boundary distance and complementary-set distance agree for a point
of a nonempty compact body in a nontrivial Euclidean space. -/
theorem boundaryDistance_eq_compl {C : Set (Point d)} [Nontrivial (Point d)]
    (hC : IsCompact C) {y : Point d} (hy : y∈C) :
    infDist y (frontier C)=infDist y Cᶜ := by
  obtain ⟨z,hz,he⟩ := hC.exists_mem_frontier_infDist_compl_eq_dist hy
  apply le_antisymm
  · rw [he]
    exact infDist_le_dist_of_mem hz
  · have hs : frontier C⊆closure Cᶜ := by
      rw [frontier_eq_closure_inter_closure]
      exact inter_subset_right
    have hh := Metric.infDist_le_infDist_of_subset (x:=y) hs (show (frontier C).Nonempty from ⟨z,hz⟩)
    rwa [infDist_closure] at hh

/-- This is the remaining distance-height statement of Lemma 4.1,
including the actual unit normal, the two equal support heights,
and both genuine distance functions. The supporting value h0 is
explicitly attained, as proved in second_support above. -/
theorem arrow_height (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point d))) {x p q : Point d}
    (hx : x∉secondBody W lam S) (ha : HasArrow W lam S x p q) :
    let w := q-p
    let n := ‖W w‖
    let ω := n⁻¹ • W w
    let h0 := lam*‖w‖^2/(2*n)
    let y := x-secondMap W lam w
    let ell := ⟪ω,x⟫_ℝ-h0
    ‖ω‖=1 ∧ ell=h0+⟪ω,y⟫_ℝ ∧
    infDist y (frontier (secondBody W lam S)) ≤ ell ∧
    ell ≤ infDist x (secondBody W lam S) := by
  dsimp only
  have hn := arrow_noloop W hx ha
  letI : Nontrivial (Point d) := ⟨⟨p,q,hn⟩⟩
  let w := q-p
  let n := ‖W w‖
  let ω := n⁻¹ • W w
  let h0 := lam*‖w‖^2/(2*n)
  let y := x-secondMap W lam w
  let ell := ⟪ω,x⟫_ℝ-h0
  change ‖ω‖=1 ∧ ell=h0+⟪ω,y⟫_ℝ ∧
    infDist y (frontier (secondBody W lam S)) ≤ ell ∧
    ell ≤ infDist x (secondBody W lam S)
  have hn0 : 0<n := norm_pos_iff.mpr (W_sub_ne_zero W hn)
  have hω : ‖ω‖=1 := by
    dsimp [ω]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn0.le)]
    change n⁻¹*n=1
    exact inv_mul_cancel₀ hn0.ne'
  have hs := second_support W hlam hS ha.1 ha.2.1 hn
  have hh0 (z : Point d) (hz : z∈secondBody W lam S) :
      -h0≤⟪ω,z⟫_ℝ ∧ ⟪ω,z⟫_ℝ≤h0 := by
    change -(lam*‖w‖^2/(2*n))≤⟪n⁻¹ • W w,z⟫_ℝ ∧
      ⟪n⁻¹ • W w,z⟫_ℝ≤lam*‖w‖^2/(2*n)
    rw [real_inner_smul_left]
    have e : lam*‖w‖^2/(2*n)=n⁻¹*(lam*‖w‖^2/2) := by
      field_simp [hn0.ne'] <;> ring <;> simp
    rw [e,←mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left (hs.2.1 z hz) (inv_nonneg.mpr hn0.le),
      mul_le_mul_of_nonneg_left (hs.1 z hz) (inv_nonneg.mpr hn0.le)⟩
  have he : ⟪ω,secondMap W lam w⟫_ℝ=2*h0 := by
    change ⟪n⁻¹ • W w,secondMap W lam w⟫_ℝ=2*(lam*‖w‖^2/(2*n))
    rw [real_inner_smul_left,secondMap_pair,real_inner_self_eq_norm_sq]
    field_simp [hn0.ne'] <;> ring <;> simp
  have hell : ell=h0+⟪ω,y⟫_ℝ := by
    change ⟪ω,x⟫_ℝ-h0=h0+⟪ω,x-secondMap W lam w⟫_ℝ
    rw [inner_sub_right,he]
    ring
  have hy : y∈secondBody W lam S := interior_subset ha.2.2
  let C := secondBody W lam S
  have hC : IsCompact C := secondBody_compact W lam
  refine ⟨hω,hell,?_,?_⟩
  · rw [boundaryDistance_eq_compl hC hy]
    let u := infDist y Cᶜ
    have hu : 0≤u := infDist_nonneg
    have hball : y-u • ω∈C := by
      have hsub := closedBall_infDist_compl_subset_closure hy
      rw [hC.isClosed.closure_eq] at hsub
      apply hsub
      rw [mem_closedBall,dist_eq_norm,show y-u • ω-y=-(u • ω) by module,norm_neg,norm_smul,
        Real.norm_of_nonneg hu,hω,mul_one]
    have hlow := (hh0 _ hball).1
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hω] at hlow
    rw [hell]
    change u≤h0+⟪ω,y⟫_ℝ
    linarith
  · obtain ⟨z,hz,hzd⟩ := hC.isClosed.exists_infDist_eq_dist ⟨y,hy⟩ x
    have hh := (hh0 z hz).2
    have hcs := real_inner_le_norm ω (x-z)
    rw [inner_sub_right,hω,one_mul,←dist_eq_norm] at hcs
    rw [hzd]
    change ⟪ω,x⟫_ℝ-h0≤dist x z
    linarith

end AcuteSets
