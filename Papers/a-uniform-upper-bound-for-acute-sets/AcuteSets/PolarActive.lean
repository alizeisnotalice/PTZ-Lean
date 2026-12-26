import AcuteSets.PackingCore
import Mathlib.Analysis.InnerProductSpace.Projection

noncomputable section
namespace AcuteSets
open Set Metric
open scoped InnerProductSpace Pointwise
variable {d : ℕ}

def polarVertices (S : Finset (Point d)) : Set (Point d) :=
  {a | ∀ p∈S, ⟪a,p⟫_ℝ≤1}

def activeVertices (S : Finset (Point d)) (a : Point d) : Finset (Point d) := by
  classical exact S.filter fun p => ⟪a,p⟫_ℝ=1

def activeSpan (S : Finset (Point d)) (a : Point d) : Submodule ℝ (Point d) :=
  Submodule.span ℝ (activeVertices S a : Set (Point d))

theorem polarVertices_zero (S : Finset (Point d)) : 0∈polarVertices S := by
  intro p hp; simp

theorem polarVertices_closed (S : Finset (Point d)) : IsClosed (polarVertices S) := by
  have he : polarVertices S = ⋂ p : Point d, ⋂ _ : p∈S, {a | ⟪a,p⟫_ℝ≤1} := by
    ext a; simp [polarVertices]
  rw [he]
  exact isClosed_iInter fun p => isClosed_iInter fun hp =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- Polar constraints at the actual finite vertices hold on their entire
convex hull, by linearity. -/
theorem polar_on_hull {S : Finset (Point d)} {a : Point d} (ha : a∈polarVertices S) :
    ∀ x∈hull S, ⟪a,x⟫_ℝ≤1 := by
  let L := innerₗ (Point d) a
  have hs : hull S⊆L ⁻¹' Iic 1 := convexHull_min (fun p hp => ha p hp)
    ((convex_Iic 1).linear_preimage L)
  exact fun x hx => hs hx

/-- An actual ball within the original hull bounds its polar. -/
theorem polarVertices_compact {S : Finset (Point d)} {r : ℝ} (hr : 0<r)
    (hball : ball (0:Point d) r⊆hull S) : IsCompact (polarVertices S) := by
  apply (isCompact_closedBall (0:Point d) (2/r)).of_isClosed_subset (polarVertices_closed S)
  intro a ha
  rw [mem_closedBall,dist_zero_right]
  by_cases hz : a=0
  · rw [hz,norm_zero]; positivity
  have hp : 0<‖a‖ := norm_pos_iff.mpr hz
  let z := (r/(2*‖a‖)) • a
  have hzn : ‖z‖=r/2 := by
    dsimp [z]
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp <;> ring
  have hzh : z∈hull S := hball (by rw [mem_ball,dist_zero_right,hzn]; linarith)
  have h := polar_on_hull ha z hzh
  change ⟪a,(r/(2*‖a‖)) • a⟫_ℝ≤1 at h
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  have he : r/(2*‖a‖)*‖a‖^2=r*‖a‖/2 := by field_simp <;> ring
  rw [he] at h
  apply (le_div_iff₀ hr).mpr
  linarith

/-- Every direction orthogonal to the active constraints permits a
small perturbation of either sign. Inactive constraints are strictly
slack on a finite set, so their common open interval contains zero. -/
theorem polar_two_sided {S : Finset (Point d)} {a v : Point d}
    (ha : a∈polarVertices S) (hv : v∈(activeSpan S a)ᗮ) :
    ∃ e : ℝ, 0<e ∧ a+e • v∈polarVertices S ∧ a-e • v∈polarVertices S := by
  classical
  let I := S.filter fun p => ⟪a,p⟫_ℝ<1
  let U : Set ℝ := ⋂ p∈I, {t : ℝ | ⟪a+t • v,p⟫_ℝ<1}
  have hU : IsOpen U := isOpen_biInter_finset fun p hp =>
    isOpen_lt ((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const)
      continuous_const
  have h0 : (0:ℝ)∈U := by
    simp only [U,mem_iInter,mem_setOf_eq,zero_smul,add_zero]
    exact fun p hp => (Finset.mem_filter.mp hp).2
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  have he : 0<r/2 := by positivity
  have hu1 : r/2∈U := hsub (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg he.le]; linarith)
  have hu2 : -(r/2)∈U := hsub (by rw [mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg he.le]; linarith)
  have hpert (t : ℝ) (ht : t∈U) : a+t • v∈polarVertices S := by
    intro p hp
    by_cases hlt : ⟪a,p⟫_ℝ<1
    · exact ((mem_iInter.mp (mem_iInter.mp ht p)) (Finset.mem_filter.mpr ⟨hp,hlt⟩)).le
    · have heq : ⟪a,p⟫_ℝ=1 := le_antisymm (ha _ hp) (le_of_not_gt hlt)
      have hact : p∈activeSpan S a := Submodule.subset_span
        (by change p∈activeVertices S a; unfold activeVertices; exact Finset.mem_filter.mpr ⟨hp,heq⟩)
      rw [inner_add_left,real_inner_smul_left,(activeSpan S a).inner_left_of_mem_orthogonal hact hv,
        mul_zero,add_zero,heq]
  refine ⟨r/2,he,hpert _ hu1,?_⟩
  simpa [neg_smul,sub_eq_add_neg] using hpert _ hu2

/-- A maximizer on the actual finite polar can always be chosen with
spanning active vertex constraints. Maximize squared norm on its
supporting face, then rule out a two-sided nonzero perturbation. -/
theorem polar_max_active {S : Finset (Point d)} (hP : IsCompact (polarVertices S))
    (x : Point d) : ∃ a∈polarVertices S, (∀ b∈polarVertices S, ⟪b,x⟫_ℝ≤⟪a,x⟫_ℝ) ∧
      activeSpan S a=⊤ := by
  obtain ⟨b,hb,hmax⟩ := hP.exists_isMaxOn (f:=fun a : Point d => ⟪a,x⟫_ℝ) ⟨0,polarVertices_zero S⟩
    (continuous_id.inner continuous_const).continuousOn
  let F := polarVertices S ∩ {a : Point d | ⟪a,x⟫_ℝ=⟪b,x⟫_ℝ}
  have hF : IsCompact F := hP.inter_right (isClosed_eq
    (continuous_id.inner continuous_const) continuous_const)
  have hbF : b∈F := ⟨hb,rfl⟩
  obtain ⟨a,ha,hamax⟩ := hF.exists_isMaxOn (f:=fun a : Point d => ‖a‖^2) ⟨b,hbF⟩ (continuous_norm.pow 2).continuousOn
  have hm (z : Point d) (hz : z∈polarVertices S) : ⟪z,x⟫_ℝ≤⟪a,x⟫_ℝ := by
    rw [ha.2]; exact hmax hz
  refine ⟨a,ha.1,hm,?_⟩
  by_contra hn
  have hn' : (activeSpan S a)ᗮ≠⊥ := fun h => hn ((Submodule.orthogonal_eq_bot_iff).mp h)
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn'
  obtain ⟨e,he,h1,h2⟩ := polar_two_sided ha.1 hv
  have hplus := hm _ h1
  have hminus := hm _ h2
  rw [inner_add_left,real_inner_smul_left] at hplus
  rw [inner_sub_left,real_inner_smul_left] at hminus
  have hz : e*⟪v,x⟫_ℝ=0 := by linarith
  have hpF : a+e • v∈F := by
    refine ⟨h1,?_⟩
    change ⟪a+e • v,x⟫_ℝ=⟪b,x⟫_ℝ
    rw [inner_add_left,real_inner_smul_left,hz,add_zero,ha.2]
  have hmF : a-e • v∈F := by
    refine ⟨h2,?_⟩
    change ⟪a-e • v,x⟫_ℝ=⟪b,x⟫_ℝ
    rw [inner_sub_left,real_inner_smul_left,hz,sub_zero,ha.2]
  have hp : ‖a+e • v‖^2≤‖a‖^2 := hamax hpF
  have hm' : ‖a-e • v‖^2≤‖a‖^2 := hamax hmF
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm'
  have hpos : 0<‖e • v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero he.ne' hv0))
  linarith

/-- Spanning active constraints uniquely determine the polar vector. -/
def polarCandidates (S : Finset (Point d)) : Set (Point d) :=
  {a | a∈polarVertices S ∧ activeSpan S a=⊤}

theorem polarCandidates_finite (S : Finset (Point d)) : (polarCandidates S).Finite := by
  classical
  apply Set.Finite.of_injOn (f:=activeVertices S) (t:=(S.powerset : Set (Finset (Point d))))
  · intro a ha
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro a ha b hb he
    have hk : activeSpan S a ≤ LinearMap.ker (innerₗ (Point d) (a-b)) := by
      apply Submodule.span_le.mpr
      intro p hp
      change p∈activeVertices S a at hp
      have hq : p∈activeVertices S b := he ▸ hp
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp hq).2
      change ⟪a,p⟫_ℝ=1 at h1
      change ⟪b,p⟫_ℝ=1 at h2
      exact LinearMap.mem_ker.mpr (by change ⟪a-b,p⟫_ℝ=0; rw [inner_sub_left,h1,h2,sub_self])
    have htop : activeSpan S a=⊤ := ha.2
    have ht : a-b∈activeSpan S a := htop.symm ▸ Submodule.mem_top
    have hz : ⟪a-b,a-b⟫_ℝ=0 := LinearMap.mem_ker.mp (hk ht)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  · exact S.powerset.finite_toSet

/-- An actual exterior point of a convex hull containing a centered ball
is strictly separated by some vector in the finite-constraint polar. -/
theorem polar_exterior {S : Finset (Point d)} {r : ℝ} (hr : 0<r)
    (hball : ball (0:Point d) r⊆hull S) {x : Point d} (hx : x∉hull S) :
    ∃ a∈polarVertices S, 1<⟪a,x⟫_ℝ := by
  have hne : (hull S).Nonempty := ⟨0,hball (mem_ball_self hr)⟩
  obtain ⟨c,hc,he⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (hull_compact (S:=S)).isComplete (hull_convex (S:=S)) x
  let v := x-c
  have hv : v≠0 := by
    intro hh
    exact hx (sub_eq_zero.mp hh ▸ hc)
  have hvn : 0<‖v‖ := norm_pos_iff.mpr hv
  have hu : ∀ z∈hull S, ⟪v,z⟫_ℝ≤⟪v,c⟫_ℝ := by
    intro z hz
    have h := (norm_eq_iInf_iff_real_inner_le_zero (hull_convex (S:=S)) hc).mp he z hz
    rw [inner_sub_right] at h
    exact sub_nonpos.mp h
  let z := (r/(2*‖v‖)) • v
  have hzn : ‖z‖=r/2 := by
    dsimp [z]
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp <;> ring
  have hz := hball (show z∈ball 0 r from by rw [mem_ball,dist_zero_right,hzn]; linarith)
  have hpos : 0<⟪v,c⟫_ℝ := by
    have hh := hu z hz
    change ⟪v,(r/(2*‖v‖)) • v⟫_ℝ≤⟪v,c⟫_ℝ at hh
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
    exact (mul_pos (by positivity) (sq_pos_of_pos hvn)).trans_le hh
  let a := (⟪v,c⟫_ℝ)⁻¹ • v
  refine ⟨a,?_,?_⟩
  · intro p hp
    change ⟪(⟪v,c⟫_ℝ)⁻¹ • v,p⟫_ℝ≤1
    rw [real_inner_smul_left,←div_eq_inv_mul]
    exact (div_le_one hpos).mpr (hu p (subset_convexHull ℝ _ hp))
  · change 1<⟪(⟪v,c⟫_ℝ)⁻¹ • v,x⟫_ℝ
    rw [real_inner_smul_left,←div_eq_inv_mul]
    apply (lt_div_iff₀ hpos).mpr
    have h : ⟪v,v⟫_ℝ=⟪v,x⟫_ℝ-⟪v,c⟫_ℝ := by
      change ⟪v,x-c⟫_ℝ=⟪v,x⟫_ℝ-⟪v,c⟫_ℝ
      rw [inner_sub_right]
    linarith [real_inner_self_pos.mpr hv]

/-- True finite halfspace representation from the convex hull of the
actual vertices when zero is interior. All finite candidates are derived,
not supplied as a halfspace-description hypothesis. -/
theorem hull_eq_finite_halfspaces {S : Finset (Point d)} {r : ℝ} (hr : 0<r)
    (hball : ball (0:Point d) r⊆hull S) :
    ∃ A : Finset (Point d), hull S={x | ∀ a∈A, ⟪a,x⟫_ℝ≤1} := by
  classical
  let A := (polarCandidates_finite S).toFinset
  refine ⟨A,?_⟩
  ext x
  constructor
  · intro hx a ha
    have ha' : a∈polarCandidates S := (Set.Finite.mem_toFinset _).mp ha
    exact polar_on_hull ha'.1 x hx
  · intro hx
    by_contra hnot
    obtain ⟨a,ha,ha1⟩ := polar_exterior hr hball hnot
    obtain ⟨b,hb,hmax,hspan⟩ := polar_max_active (polarVertices_compact hr hball) x
    have hbA : b∈A := (Set.Finite.mem_toFinset _).mpr ⟨hb,hspan⟩
    exact not_lt_of_ge (hx b hbA) (ha1.trans_le (hmax a ha))

end AcuteSets
