import AcuteSets.BrunnMinkowski
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Module

noncomputable section
namespace AcuteSets
open MeasureTheory Set Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {d : ℕ} {S : Finset (Point d)}

abbrev hull (S : Finset (Point d)) : Set (Point d) := convexHull ℝ (S : Set (Point d))
def differenceBody (S : Finset (Point d)) : Set (Point d) :=
  (1/2:ℝ) • (hull S - hull S)
def outerBody (S : Finset (Point d)) : Set (Point d) :=
  (1/2:ℝ) • (hull S + differenceBody S)
def parentCell (S : Finset (Point d)) (p : Point d) : Set (Point d) :=
  (1/2:ℝ) • (({p}:Set (Point d)) + differenceBody S)

theorem hull_convex : Convex ℝ (hull S) := convex_convexHull ℝ _
theorem hull_compact : IsCompact (hull S) := S.finite_toSet.isCompact_convexHull
theorem D_convex : Convex ℝ (differenceBody S) := (hull_convex.sub hull_convex).smul _
theorem D_compact : IsCompact (differenceBody S) := by
  rw [differenceBody,sub_eq_add_neg]
  exact (hull_compact.add hull_compact.neg).smul _
theorem B_convex : Convex ℝ (outerBody S) := (hull_convex.add D_convex).smul _
theorem B_compact : IsCompact (outerBody S) := (hull_compact.add D_compact).smul _
theorem cell_convex (p : Point d) : Convex ℝ (parentCell S p) :=
  ((convex_singleton p).add D_convex).smul _
theorem cell_compact (p : Point d) : IsCompact (parentCell S p) :=
  (isCompact_singleton.add D_compact).smul _

/-- On a finite acute set the displacement functional is strictly smallest at p
and strictly greatest at q. This is exactly the acute angle condition at both
endpoints. The special comparison with the opposite endpoint is also proved. -/
theorem vertex_min (hS : IsAcute (S : Set (Point d))) {p q z : Point d}
    (hp : p∈S) (hq : q∈S) (hz : z∈S) (hpq : p≠q) (hpz : p≠z) :
    ⟪q-p,p⟫_ℝ < ⟪q-p,z⟫_ℝ := by
  by_cases hqz : q=z
  · subst z
    have hw : 0 < ⟪q-p,q-p⟫_ℝ := real_inner_self_pos.mpr (sub_ne_zero.mpr hpq.symm)
    rw [inner_sub_right] at hw
    linarith
  · have hw := hS q hq p hp z hz hpq.symm hqz hpz
    rw [inner_sub_right] at hw
    linarith

theorem vertex_max (hS : IsAcute (S : Set (Point d))) {p q z : Point d}
    (hp : p∈S) (hq : q∈S) (hz : z∈S) (hpq : p≠q) (hqz : q≠z) :
    ⟪q-p,z⟫_ℝ < ⟪q-p,q⟫_ℝ := by
  have hh := vertex_min hS hq hp hz hpq.symm hqz
  rw [show p-q=-(q-p) by abel,inner_neg_left,inner_neg_left] at hh
  linarith

theorem vertex_range (hS : IsAcute (S : Set (Point d))) {p q z : Point d}
    (hp : p∈S) (hq : q∈S) (hz : z∈S) (hpq : p≠q) :
    ⟪q-p,p⟫_ℝ ≤ ⟪q-p,z⟫_ℝ ∧ ⟪q-p,z⟫_ℝ ≤ ⟪q-p,q⟫_ℝ := by
  constructor
  · by_cases hpz : p=z
    · rw [hpz]
    · exact (vertex_min hS hp hq hz hpq hpz).le
  · by_cases hqz : q=z
    · rw [hqz]
    · exact (vertex_max hS hp hq hz hpq hqz).le

theorem hull_range (hS : IsAcute (S : Set (Point d))) {p q z : Point d}
    (hp : p∈S) (hq : q∈S) (hpq : p≠q) (hz : z∈hull S) :
    ⟪q-p,p⟫_ℝ ≤ ⟪q-p,z⟫_ℝ ∧ ⟪q-p,z⟫_ℝ ≤ ⟪q-p,q⟫_ℝ := by
  let L : Point d →ₗ[ℝ] ℝ := innerₗ (Point d) (q-p)
  have h : hull S ⊆ L ⁻¹' Icc (L p) (L q) := convexHull_min
    (fun x hx => vertex_range hS hp hq hx hpq)
    ((convex_Icc _ _).linear_preimage L)
  exact h hz

/-- Uniqueness of the minimizer extends from the vertices to the full convex
hull. This is used later to exclude coincident supporting functionals in
the directed-matching moments. -/
theorem hull_min_unique (hS : IsAcute (S : Set (Point d))) {p q z : Point d}
    (hp : p∈S) (hq : q∈S) (hpq : p≠q) (hz : z∈hull S)
    (he : ⟪q-p,z⟫_ℝ=⟪q-p,p⟫_ℝ) : z=p := by
  classical
  obtain ⟨a,ha,ha1,hsum⟩ := Finset.mem_convexHull'.mp hz
  have hzero : ∑ x∈S,a x*(⟪q-p,x⟫_ℝ-⟪q-p,p⟫_ℝ)=0 := by
    rw [←hsum,inner_sum] at he
    simp_rw [real_inner_smul_right] at he
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ha1,one_mul]
    exact sub_eq_zero.mpr he
    -- The displayed equality is linear in the finite coefficients.
  have hz0 (x : Point d) (hx : x∈S) (hxp : x≠p) : a x = 0 := by
    have hnn (v : Point d) (hv : v∈S) :
        0≤a v*(⟪q-p,v⟫_ℝ-⟪q-p,p⟫_ℝ) :=
      mul_nonneg (ha v hv) (sub_nonneg.mpr (vertex_range hS hp hq hv hpq).1)
    have hh := Finset.single_le_sum hnn hx
    rw [hzero] at hh
    have hpos := sub_pos.mpr (vertex_min hS hp hq hx hpq hxp.symm)
    exact le_antisymm (nonpos_of_mul_nonpos_left hh hpos) (ha x hx)
  have hap : a p=1 := by
    have hh : ∑ x∈S,a x = a p := Finset.sum_eq_single p
      (fun z hz hzp=>hz0 z hz hzp) (fun h => (h hp).elim)
    exact hh.symm.trans ha1
  rw [←hsum,Finset.sum_eq_single p]
  · rw [hap,one_smul]
  · intro x hx hxp; rw [hz0 x hx hxp,zero_smul]
  · intro h; exact (h hp).elim

theorem hull_max_unique (hS : IsAcute (S : Set (Point d))) {p q z : Point d}
    (hp : p∈S) (hq : q∈S) (hpq : p≠q) (hz : z∈hull S)
    (he : ⟪q-p,z⟫_ℝ=⟪q-p,q⟫_ℝ) : z=q := by
  apply hull_min_unique hS hq hp hpq.symm hz
  rw [show p-q=-(q-p) by abel,inner_neg_left,inner_neg_left,he]

theorem D_neg {x : Point d} (hx : x∈differenceBody S) : -x∈differenceBody S := by
  rcases hx with ⟨v,⟨p,hp,q,hq,rfl⟩,rfl⟩
  exact ⟨q-p,⟨q,hq,p,hp,rfl⟩,by rw [←smul_neg,neg_sub]⟩

theorem D_symmetric : -differenceBody S=differenceBody S := by
  ext x; constructor
  · intro hx
    have h' : -x∈differenceBody S := by simpa using hx
    simpa using D_neg h'
  · intro hx
    simpa using D_neg hx

/-- B-B = 2D is a genuine identity of the two Minkowski sets. -/
theorem B_difference : outerBody S-outerBody S=(2:ℝ) • differenceBody S := by
  apply Subset.antisymm
  · rintro x ⟨a,⟨_,⟨p,hp,u,hu,rfl⟩,rfl⟩,b,⟨_,⟨q,hq,v,hv,rfl⟩,rfl⟩,rfl⟩
    have hpq : (1/2:ℝ) • (p-q)∈differenceBody S :=
      smul_mem_smul_set (sub_mem_sub hp hq)
    have huv : (1/2:ℝ) • u+(1/2:ℝ) • (-v)∈differenceBody S :=
      D_convex hu (D_neg hv) (by norm_num) (by norm_num) (by norm_num)
    have hh := D_convex hpq huv (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
    refine ⟨_,hh,?_⟩
    module
  · rintro x ⟨z,⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩,rfl⟩
    let z := (1/2:ℝ) • (p-q)
    have hz : z∈differenceBody S := smul_mem_smul_set (sub_mem_sub hp hq)
    refine ⟨(1/2:ℝ) • (p+z),smul_mem_smul_set (add_mem_add hp hz),
      (1/2:ℝ) • (q+(-z)),smul_mem_smul_set (add_mem_add hq (D_neg hz)),?_⟩
    dsimp [z]; module

theorem cell_subset_B {p : Point d} (hp : p∈S) : parentCell S p⊆outerBody S := by
  rintro x ⟨v,⟨a,ha,b,hb,rfl⟩,rfl⟩
  have he : a=p := mem_singleton_iff.mp ha
  subst a
  exact smul_mem_smul_set (add_mem_add (subset_convexHull ℝ _ hp) hb)

/-- The supporting distance of D in the displacement direction is exact. -/
theorem D_support (hS : IsAcute (S : Set (Point d))) {p q : Point d}
    (hp : p∈S) (hq : q∈S) (hpq : p≠q) :
    (∀ x∈differenceBody S, ⟪q-p,x⟫_ℝ ≤ ‖q-p‖^2/2) ∧
    (1/2:ℝ) • (q-p)∈differenceBody S ∧
    ⟪q-p,(1/2:ℝ) • (q-p)⟫_ℝ = ‖q-p‖^2/2 := by
  refine ⟨?_,smul_mem_smul_set (sub_mem_sub (subset_convexHull ℝ _ hq) (subset_convexHull ℝ _ hp)),?_⟩
  · rintro x ⟨v,⟨a,ha,b,hb,rfl⟩,rfl⟩
    obtain ⟨ha1,ha2⟩ := hull_range hS hp hq hpq ha
    obtain ⟨hb1,hb2⟩ := hull_range hS hp hq hpq hb
    rw [real_inner_smul_right,inner_sub_right,←real_inner_self_eq_norm_sq,inner_sub_right]
    linarith
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq]; ring

/-- A nonzero linear functional bounded above on a set is strictly bounded
at every point of its ordinary interior. The positive perturbation is explicit. -/
theorem strict_inside_upper {A : Set (Point d)} {w x : Point d} {c : ℝ}
    (hw : w≠0) (hA : ∀ y∈A, ⟪w,y⟫_ℝ≤c) (hx : x∈interior A) :
    ⟪w,x⟫_ℝ<c := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let e := r/(2*‖w‖)
  have hp : 0<‖w‖ := norm_pos_iff.mpr hw
  have he : 0<e := div_pos hr (by positivity)
  have hy : x+e • w∈A := hball (by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg he.le]
    dsimp [e]
    have eq : r/(2*‖w‖)*‖w‖=r/2 := by field_simp <;> ring
    rw [eq]
    linarith)
  have hh := hA _ hy
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
  nlinarith [mul_pos he (sq_pos_of_pos hp)]

end AcuteSets
