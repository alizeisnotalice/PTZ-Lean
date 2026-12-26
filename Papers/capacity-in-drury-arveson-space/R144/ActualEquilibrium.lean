import R144.ActualAtomic
import R144.Main

/-! Actual finite equilibrium charges by the real Hilbert projection theorem
on the convex hull of genuine reproducing vectors. -/
namespace R144.Actual
open Complex Set
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local instance druryReal : InnerProductSpace ℝ (DruryHilbert H) :=
  InnerProductSpace.rclikeToReal ℂ _

def finiteHull (S : Finset (Ball H)) : Set (DruryHilbert H) :=
  convexHull ℝ (kernelVector '' (S:Set (Ball H)))

lemma hull_isCompact (S : Finset (Ball H)) : IsCompact (finiteHull S) :=
  (S.finite_toSet.image kernelVector).isCompact_convexHull

lemma hull_convex (S : Finset (Ball H)) : Convex ℝ (finiteHull S) := convex_convexHull _ _

lemma kernelVector_mem_hull {S : Finset (Ball H)} {x : Ball H} (hx : x∈S) :
    kernelVector x∈finiteHull S := subset_convexHull ℝ _ ⟨x,hx,rfl⟩

lemma hull_iff_weights {S : Finset (Ball H)} {p : DruryHilbert H} :
    p∈finiteHull S ↔ ∃ w : Ball H→ℝ,
      (∀ x∈S,0≤w x) ∧ atomicMass S w=1 ∧ atomicVector S w=p := by
  classical
  have he : (kernelVector '' (S:Set (Ball H))) = (S.image kernelVector:Set (DruryHilbert H)) := by simp
  unfold finiteHull
  rw [he,Finset.mem_convexHull']
  constructor
  · rintro ⟨a,ha,hm,hv⟩
    let w : Ball H→ℝ := fun x=>a (kernelVector x)
    have hi : Set.InjOn (@kernelVector H _ _) (S:Set (Ball H)) := kernelVector_injective.injOn
    refine ⟨w,fun x hx=>ha _ (Finset.mem_image_of_mem _ hx),?_,?_⟩
    · unfold atomicMass w
      rwa [←Finset.sum_image hi]
    · unfold atomicVector w
      rw [Finset.sum_image hi] at hv
      exact hv
  · rintro ⟨w,hw,hm,hv⟩
    letI : Nonempty (Ball H) := ⟨⟨0,by simp [openUnitBall]⟩⟩
    let a : DruryHilbert H→ℝ := fun p=>w (Function.invFun kernelVector p)
    have hinj : Function.Injective (@kernelVector H _ _) := kernelVector_injective
    have hai : ∀ x,a (kernelVector x)=w x := fun x=>by unfold a; rw [Function.leftInverse_invFun hinj]
    refine ⟨a,?_,?_,?_⟩
    · intro p hp
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      rw [hai]
      exact hw z hz
    · rw [Finset.sum_image hinj.injOn]
      simp_rw [hai]
      exact hm
    · rw [Finset.sum_image hinj.injOn]
      simp_rw [hai]
      exact hv

/-- The nearest vector to zero in a true finite convex hull; the variational
inequality is exactly the Hilbert projection theorem. -/
theorem exists_finite_projection (S : Finset (Ball H)) (hS : S.Nonempty) :
    ∃ p∈finiteHull S, (∀ q∈finiteHull S,‖p‖≤‖q‖) ∧
      (∀ x∈S,‖p‖^2≤(druryEval p x).re) := by
  obtain ⟨x,hx⟩ := hS
  have hn : (finiteHull S).Nonempty := ⟨kernelVector x,kernelVector_mem_hull hx⟩
  obtain ⟨p,hp,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn (hull_isCompact S).isComplete (hull_convex S) (0:DruryHilbert H)
  have hh := (norm_eq_iInf_iff_real_inner_le_zero (hull_convex S) hp).mp hmin
  refine ⟨p,hp,?_,?_⟩
  · intro q hq
    calc
      ‖p‖ = ‖(0:DruryHilbert H)-p‖ := by simp
      _ = _ := hmin
      _ ≤ ‖(0:DruryHilbert H)-q‖ := by
        exact ciInf_le (f:=fun w : finiteHull S => ‖(0:DruryHilbert H)-(w:DruryHilbert H)‖)
          ⟨0,fun b hb=>by
            obtain ⟨a,ha⟩ := Set.mem_range.mp hb
            rw [←ha]
            exact norm_nonneg _⟩ ⟨q,hq⟩
      _ = _ := by simp
  · intro z hz
    have hh' := hh (kernelVector z) (kernelVector_mem_hull hz)
    rw [zero_sub,inner_neg_left,inner_sub_right] at hh'
    have he : ⟪p,p⟫_ℝ=‖p‖^2 := real_inner_self_eq_norm_sq _
    rw [he,real_inner_comm] at hh'
    change -( (druryEval p z).re - ‖p‖^2)≤0 at hh'
    linarith

lemma atomicMass_scale (S : Finset (Ball H)) (w : Ball H→ℝ) (a : ℝ) :
    atomicMass S (fun x=>a*w x)=a*atomicMass S w := by
  simp [atomicMass,Finset.mul_sum]

lemma atomicPotential_scale (S : Finset (Ball H)) (w : Ball H→ℝ) (a : ℝ) (x : Ball H) :
    atomicPotential S (fun z=>a*w z) x=a*atomicPotential S w x := by
  simp [atomicPotential,Finset.mul_sum,mul_assoc]

lemma atomicVector_scale (S : Finset (Ball H)) (w : Ball H→ℝ) (a : ℝ) :
    atomicVector S (fun z=>a*w z)=(a:ℂ) • atomicVector S w := by
  unfold atomicVector
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Complex.ofReal_mul,mul_smul]

lemma positive_support_potential {S : Finset (Ball H)} {w : Ball H→ℝ}
    (hw : ∀ x∈S,0≤w x) (x : Ball H) :
    atomicPotential (S.filter (fun z=>0<w z)) w x=atomicPotential S w x := by
  unfold atomicPotential
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  split_ifs with h
  · rfl
  · have h0 : w z=0 := le_antisymm (not_lt.mp h) (hw z hz)
    simp [h0]

lemma positive_support_mass {S : Finset (Ball H)} {w : Ball H→ℝ}
    (hw : ∀ x∈S,0≤w x) :
    atomicMass (S.filter (fun z=>0<w z)) w=atomicMass S w := by
  unfold atomicMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  split_ifs with h
  · rfl
  · exact (le_antisymm (not_lt.mp h) (hw z hz)).symm

lemma positive_support_vector {S : Finset (Ball H)} {w : Ball H→ℝ}
    (hw : ∀ x∈S,0≤w x) :
    atomicVector (S.filter (fun z=>0<w z)) w=atomicVector S w := by
  unfold atomicVector
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  split_ifs with h
  · rfl
  · have h0 : w z=0 := le_antisymm (not_lt.mp h) (hw z hz)
    simp [h0]

/-- For the genuine projected vector p in the finite hull we produce its
actual nonnegative equilibrium charge, with mass and norm square c and
pointwise lower and upper potential estimates. -/
theorem finite_equilibrium (S : Finset (Ball H)) (hS : S.Nonempty) :
    ∃ (p : DruryHilbert H) (T : Finset (Ball H)) (w : Ball H→ℝ) (c : ℝ),
      p∈finiteHull S ∧ (∀ q∈finiteHull S,‖p‖≤‖q‖) ∧ T⊆S ∧ (∀ z∈T,0≤w z) ∧
      0<c ∧ c=(‖p‖^2)⁻¹ ∧ atomicMass T w=c ∧
      atomicVector T w=(c:ℂ) • p ∧ ‖atomicVector T w‖^2=c ∧
      (∀ x∈S,1≤atomicPotential T w x) ∧ (∀ x∈T,atomicPotential T w x=1) ∧
      (∀ x : Ball H,atomicPotential T w x≤1440) := by
  classical
  obtain ⟨p,hp,hpmin,hU⟩ := exists_finite_projection S hS
  obtain ⟨a,ha,hm,hv⟩ := hull_iff_weights.mp hp
  let e := ‖p‖^2
  have he : 0<e := by
    have hh := atomicEnergy_ge_half_mass_sq ha
    rw [hm,hv] at hh
    change 0<‖p‖^2
    linarith
  let c := e⁻¹
  have hc : 0<c := inv_pos.mpr he
  have hU' : ∀ z∈S,e≤atomicPotential S a z := by
    intro z hz
    rw [←atomicEval,hv]
    exact hU z hz
  have hsum : ∑ z∈S,a z*(atomicPotential S a z-e)=0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←atomicEnergy,←Finset.sum_mul,hv]
    change e-atomicMass S a*e=0
    rw [hm,one_mul,sub_self]
  let T := S.filter (fun z=>0<a z)
  let w := fun z => c*a z
  have hT : T⊆S := Finset.filter_subset _ _
  have hw : ∀ z∈T,0≤w z := fun z hz=>mul_nonneg hc.le (ha z (hT hz))
  have hEq : ∀ z∈T,atomicPotential S a z=e := by
    intro z hz
    have hs := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z hz=>mul_nonneg (ha z hz) (sub_nonneg.mpr (hU' z hz)))).mp hsum z (hT hz)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (ne_of_gt (Finset.mem_filter.mp hz).2))
  have hpw : ∀ x,atomicPotential T w x=c*atomicPotential S a x := by
    intro x
    rw [show w=(fun z=>c*a z) from rfl,atomicPotential_scale,positive_support_potential ha]
  have h1 : c*e=1 := inv_mul_cancel₀ he.ne'
  have hTeq : ∀ x∈T,atomicPotential T w x=1 := by
    intro x hx
    rw [hpw,hEq x hx,h1]
  have hvw : atomicVector T w=(c:ℂ) • p := by
    rw [show w=(fun z=>c*a z) from rfl,atomicVector_scale,positive_support_vector ha,hv]
  have hmw : atomicMass T w=c := by
    rw [show w=(fun z=>c*a z) from rfl,atomicMass_scale,positive_support_mass ha,hm,mul_one]
  refine ⟨p,T,w,c,hp,hpmin,hT,hw,hc,rfl,hmw,hvw,?_,?_,hTeq,?_⟩
  · rw [atomicEnergy]
    calc
      _ = ∑ z∈T,w z := Finset.sum_congr rfl (fun z hz=>by rw [hTeq z hz,mul_one])
      _ = c := hmw
  · intro x hx
    rw [hpw,←h1]
    exact mul_le_mul_of_nonneg_left (hU' x hx) hc.le
  · intro x
    exact actual_atomic_weak_max hw (fun x hx=>(hTeq x hx).le) x

end
end R144.Actual
