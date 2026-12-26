import AcuteSets.ArrowLiteral
import AcuteSets.Whitening

noncomputable section
namespace AcuteSets
open Set
open scoped InnerProductSpace Pointwise
variable {d : ℕ} {S : Finset (Point d)}

/-- The original inner product expressed in arbitrary invertible W
coordinates, hence a genuine positive definite self-adjoint metric. -/
def metricMap (W : Point d ≃L[ℝ] Point d) : Point d →L[ℝ] Point d :=
  (ContinuousLinearMap.adjoint W.symm.toContinuousLinearMap).comp W.symm.toContinuousLinearMap

theorem metricMap_pair (W : Point d ≃L[ℝ] Point d) (u v : Point d) :
    ⟪u,metricMap W v⟫_ℝ=⟪W.symm u,W.symm v⟫_ℝ := by
  rw [metricMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem metricMap_pos (W : Point d ≃L[ℝ] Point d) {v : Point d} (hv : v≠0) :
    0<⟪v,metricMap W v⟫_ℝ := by
  rw [metricMap_pair,real_inner_self_pos]
  intro h
  exact hv (W.symm.injective (h.trans (map_zero W.symm).symm))

/-- The manuscript's actual second-coordinate map is T W=λM W. -/
theorem secondMap_metric (W : Point d ≃L[ℝ] Point d) (lam : ℝ) (x : Point d) :
    secondMap W lam x=lam • metricMap W (W x) := by
  rw [secondMap,metricMap,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
  congr 1
  exact congrArg (ContinuousLinearMap.adjoint W.symm.toContinuousLinearMap) (W.symm_apply_apply x).symm

/-- Exact normalized supporting vector in the covariance coordinates. -/
def edgeDual (W : Point d ≃L[ℝ] Point d) (p q : Point d) : Point d :=
  let w := W (q-p)
  (⟪w,metricMap W w⟫_ℝ)⁻¹ • metricMap W w

theorem edgeDual_pair (W : Point d ≃L[ℝ] Point d) (p q z : Point d) :
    ⟪edgeDual W p q,W z⟫_ℝ= (‖q-p‖^2)⁻¹ * ⟪q-p,z⟫_ℝ := by
  change ⟪(⟪W (q-p),metricMap W (W (q-p))⟫_ℝ)⁻¹ • metricMap W (W (q-p)),W z⟫_ℝ=
    (‖q-p‖^2)⁻¹*⟪q-p,z⟫_ℝ
  rw [real_inner_smul_left,metricMap_pair,W.symm_apply_apply,real_inner_self_eq_norm_sq]
  congr 1
  rw [real_inner_comm (W z) (metricMap W (W (q-p))),metricMap_pair,
    W.symm_apply_apply,W.symm_apply_apply,real_inner_comm (q-p) z]

theorem edgeDual_normalized (W : Point d ≃L[ℝ] Point d) {p q : Point d} (hpq : p≠q) :
    ⟪edgeDual W p q,W (q-p)⟫_ℝ=1 := by
  rw [edgeDual_pair,real_inner_self_eq_norm_sq,inv_mul_cancel₀]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))

/-- True support h_{W D}(b_w)=1/2; all quantities are actual
transformed vectors, not postulated dual constraints. -/
theorem edgeDual_support (W : Point d ≃L[ℝ] Point d) (hS : IsAcute (S:Set (Point d)))
    {p q : Point d} (hp : p∈S) (hq : q∈S) (hn : p≠q) :
    supportValue (W '' differenceBody S) (edgeDual W p q)=1/2 := by
  obtain ⟨hs,hm,he⟩ := D_support hS hp hq hn
  have hn0 : 0<‖q-p‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))
  apply supportValue_eq (mem_image_of_mem W hm)
  · rw [edgeDual_pair,he]
    field_simp [hn0.ne']
  · rintro z ⟨x,hx,rfl⟩
    rw [edgeDual_pair,←div_eq_inv_mul]
    exact (div_le_iff₀ hn0).mpr (by nlinarith [hs x hx])

/-- Unique supporting endpoint maximum at the genuine transformed hull. -/
theorem edgeDual_hull_max_unique (W : Point d ≃L[ℝ] Point d) (hS : IsAcute (S:Set (Point d)))
    {p q x : Point d} (hp : p∈S) (hq : q∈S) (hn : p≠q) (hx : x∈hull S) :
    ⟪edgeDual W p q,W x⟫_ℝ≤⟪edgeDual W p q,W q⟫_ℝ ∧
      (⟪edgeDual W p q,W x⟫_ℝ=⟪edgeDual W p q,W q⟫_ℝ → x=q) := by
  have hn0 : 0<‖q-p‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))
  rw [edgeDual_pair,edgeDual_pair]
  refine ⟨mul_le_mul_of_nonneg_left (hull_range hS hp hq hn hx).2 (inv_nonneg.mpr hn0.le),?_⟩
  intro he
  have hh : ⟪q-p,x⟫_ℝ=⟪q-p,q⟫_ℝ := (mul_left_cancel₀ (inv_ne_zero hn0.ne') he)
  exact hull_max_unique hS hp hq hn hx hh

/-- Distinct targets force distinct normalized edge supporting vectors.
This supplies the strict nonzero cancellation used in both cone moments. -/
theorem edgeDual_distinct_targets (W : Point d ≃L[ℝ] Point d) (hS : IsAcute (S:Set (Point d)))
    {p q a b : Point d} (hp : p∈S) (hq : q∈S) (ha : a∈S) (hb : b∈S)
    (hpq : p≠q) (hab : a≠b) (hqb : q≠b) : edgeDual W p q≠edgeDual W a b := by
  intro he
  have h1 := edgeDual_hull_max_unique W hS hp hq hpq (subset_convexHull ℝ _ hb)
  have h2 := edgeDual_hull_max_unique W hS ha hb hab (subset_convexHull ℝ _ hq)
  rw [←he] at h2
  exact hqb (h1.2 (le_antisymm h1.1 h2.1)).symm

end AcuteSets
