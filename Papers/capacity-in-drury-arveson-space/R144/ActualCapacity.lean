import R144.ActualEquilibrium
import Mathlib.Analysis.Convex.Integral

namespace R144.Actual
open Complex Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1200000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local instance druryRealCap : InnerProductSpace ℝ (DruryHilbert H) :=
  InnerProductSpace.rclikeToReal ℂ _

def closedKernelHull (E : Set (Ball H)) : Set (DruryHilbert H) :=
  closure (convexHull ℝ (kernelVector '' E))

/-- The convex hull formulation of capacity. Equality to the actual
probability energy infimum will be proved below, rather than assumed. -/
def hullCapacity (E : Set (Ball H)) : ℝ := by
  classical
  exact if E.Nonempty then ((⨅ p : closedKernelHull E,‖(p:DruryHilbert H)‖)^2)⁻¹ else 0

lemma hullCapacity_nonneg (E : Set (Ball H)) : 0≤hullCapacity E := by
  classical
  unfold hullCapacity
  split_ifs <;> positivity

lemma finiteHull_subset_closed {S : Finset (Ball H)} {E : Set (Ball H)}
    (hS : (S:Set (Ball H))⊆E) : finiteHull S⊆closedKernelHull E :=
  (convexHull_mono (image_subset _ hS)).trans subset_closure

/-- Every actual finite convex combination in the hull is represented by
a finite subset of the original ball set. -/
lemma convexHull_kernel_finite {E : Set (Ball H)} {p : DruryHilbert H}
    (hp : p∈convexHull ℝ (kernelVector '' E)) :
    ∃ S : Finset (Ball H), (S:Set (Ball H))⊆E ∧ p∈finiteHull S := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at hp
  obtain ⟨T,hp⟩ := mem_iUnion.mp hp
  obtain ⟨hT,hp⟩ := mem_iUnion.mp hp
  letI : Nonempty (Ball H) := ⟨⟨0,by simp [openUnitBall]⟩⟩
  let g : DruryHilbert H → Ball H := Function.invFun kernelVector
  have hg : ∀ z∈T,kernelVector (g z)=z := fun z hz=>
    Function.invFun_eq ((hT hz).imp (fun x hx=>hx.2))
  let S := T.image g
  have hS : (S:Set (Ball H))⊆E := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hy,he⟩ := hT hz
    have heq : g z=y := kernelVector_injective ((hg z hz).trans he.symm)
    exact heq.symm ▸ hy
  refine ⟨S,hS,?_⟩
  apply convexHull_mono ?_ hp
  intro z hz
  exact ⟨g z,Finset.mem_image_of_mem _ hz,hg z hz⟩

lemma closedKernelHull_norm_lower {E : Set (Ball H)} {p : DruryHilbert H}
    (hp : p∈closedKernelHull E) : (1:ℝ)/2≤‖p‖^2 := by
  apply closure_minimal ?_ (isClosed_le continuous_const (continuous_norm.pow 2)) hp
  intro q hq
  obtain ⟨S,hS,hq⟩ := convexHull_kernel_finite hq
  obtain ⟨w,hw,hm,hv⟩ := hull_iff_weights.mp hq
  have h := atomicEnergy_ge_half_mass_sq hw
  rw [hm,hv] at h
  simpa using h

/-- Actual equilibrium vector of the closed kernel convex hull, and the
pointwise lower bound on E from Hilbert projection. -/
theorem exists_hull_projection {E : Set (Ball H)} (hE : E.Nonempty) :
    ∃ p∈closedKernelHull E,
      (∀ q∈closedKernelHull E,‖p‖≤‖q‖) ∧
      (∀ x∈E,‖p‖^2≤(druryEval p x).re) ∧
      0<‖p‖^2 ∧ hullCapacity E=(‖p‖^2)⁻¹ := by
  obtain ⟨x,hx⟩ := hE
  let C := closedKernelHull E
  have hk : ∀ z∈E,kernelVector z∈C := fun z hz=>subset_closure (subset_convexHull ℝ _ ⟨z,hz,rfl⟩)
  have hn : C.Nonempty := ⟨kernelVector x,hk x hx⟩
  have hconv : Convex ℝ C := (convex_convexHull _ _).closure
  have hclosed : IsClosed C := isClosed_closure
  obtain ⟨p,hp,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn hclosed.isComplete hconv (0:DruryHilbert H)
  have hlow := closedKernelHull_norm_lower hp
  have he : 0<‖p‖^2 := by linarith
  have hmin' : ‖p‖=⨅ q : C,‖(q:DruryHilbert H)‖ := by simpa using hmin
  refine ⟨p,hp,?_,?_,he,?_⟩
  · intro q hq
    rw [hmin']
    exact ciInf_le (f:=fun q : C => ‖(q:DruryHilbert H)‖)
      ⟨0,fun b hb=>by obtain ⟨a,ha⟩ := mem_range.mp hb; rw [←ha]; exact norm_nonneg _⟩ ⟨q,hq⟩
  · intro z hz
    have hh := (norm_eq_iInf_iff_real_inner_le_zero hconv hp).mp hmin (kernelVector z) (hk z hz)
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm] at hh
    change -((druryEval p z).re-‖p‖^2)≤0 at hh
    linarith
  · unfold hullCapacity
    rw [if_pos (show E.Nonempty from ⟨x,hx⟩),←hmin']

/-- For every strictly smaller real threshold than the true convex-hull
capacity there exists a finite actual equilibrium on a subset of E whose
mass exceeds that threshold. No weak compactness of probability measures
is assumed in this approximation. -/
theorem finite_equilibrium_approx {E : Set (Ball H)} (hE : E.Nonempty)
    {b : ℝ} (hb : b<hullCapacity E) :
    ∃ (S T : Finset (Ball H)) (w : Ball H→ℝ) (c : ℝ),
      (S:Set (Ball H))⊆E ∧ T⊆S ∧ (∀ z∈T,0≤w z) ∧ b<c ∧ 0<c ∧
      atomicMass T w=c ∧ ‖atomicVector T w‖^2=c ∧
      (∀ x∈T,atomicPotential T w x=1) ∧ (∀ x : Ball H,atomicPotential T w x≤1440) := by
  classical
  obtain ⟨p,hp,hmin,hU,he,hcap⟩ := exists_hull_projection hE
  have hbe : b*‖p‖^2<1 := by
    rw [hcap,←one_div] at hb
    exact (lt_div_iff₀ he).mp hb
  have hcont : Continuous fun q : DruryHilbert H => b*‖q‖^2 :=
    continuous_const.mul (continuous_norm.pow 2)
  have hopen : IsOpen {q : DruryHilbert H | b*‖q‖^2<1} := isOpen_lt hcont continuous_const
  have hmem : p∈{q : DruryHilbert H | b*‖q‖^2<1} := hbe
  obtain ⟨q,hqOpen,hqHull⟩ := (mem_closure_iff.mp hp) _ hopen hmem
  obtain ⟨S,hS,hqFinite⟩ := convexHull_kernel_finite hqHull
  have hSn : S.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro heS
    simp [finiteHull,heS] at hqFinite
  obtain ⟨r,T,w,c,hr,hrmin,hT,hw,hc,hce,hm,hv,hn,h1,htEq,hmax⟩ := finite_equilibrium S hSn
  refine ⟨S,T,w,c,hS,hT,hw,?_,hc,hm,hn,htEq,hmax⟩
  have hre : 0<‖r‖^2 := by
    have hh := closedKernelHull_norm_lower (finiteHull_subset_closed hS hr)
    linarith
  by_cases hb0 : b≤0
  · exact hb0.trans_lt hc
  have hq0 : b*‖q‖^2<1 := hqOpen
  have hmul : b*‖r‖^2≤b*‖q‖^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hrmin q hqFinite) 2) (le_of_lt (not_le.mp hb0))
  rw [hce,←one_div]
  exact (lt_div_iff₀ hre).mpr (hmul.trans_lt hq0)

end
end R144.Actual
