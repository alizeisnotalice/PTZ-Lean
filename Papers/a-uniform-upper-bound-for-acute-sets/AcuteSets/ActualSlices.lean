import AcuteSets.BrunnMinkowski
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace Pointwise ENNReal
variable {n : ℕ}

/-- An arbitrary given unit direction becomes the first vector in an
actual orthonormal basis of the ambient Euclidean space. -/
theorem exists_directional_basis {a : Point (n+1)} (ha : ‖a‖=1) :
    ∃ B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)), B 0=a := by
  let v : Fin (n+1) → Point (n+1) := fun _ => a
  let s : Set (Fin (n+1)) := {0}
  have ho : Orthonormal ℝ (s.restrict v) := by
    refine ⟨fun _=>ha,?_⟩
    intro i j hij
    exfalso
    apply hij
    apply Subtype.ext
    exact (mem_singleton_iff.mp i.property).trans (mem_singleton_iff.mp j.property).symm
  obtain ⟨B,hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin,Fintype.card_fin])
  exact ⟨B,hB 0 (mem_singleton 0)⟩

/-- True volume-preserving standard coordinates in which a given direction
is the first coordinate. -/
def basisCoords (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    Point (n+1) ≃L[ℝ] R193.Actual.RealCoords (n+1) :=
  B.repr.toContinuousLinearEquiv.trans (coord (n+1))

theorem basisCoords_preserving (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    MeasurePreserving (basisCoords B) volume volume :=
  (coord_preserving (n+1)).comp B.measurePreserving_repr

theorem basisCoords_first (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (x : Point (n+1)) :
    basisCoords B x 0=⟪B 0,x⟫_ℝ := B.repr_apply_apply x 0

abbrev realCons (t : ℝ) (z : R193.Actual.RealCoords n) : R193.Actual.RealCoords (n+1) := Fin.cons t z

/-- Actual section in the product-coordinate hyperplane x₀=t. -/
def sectionAt (C : Set (R193.Actual.RealCoords (n+1))) (t : ℝ) :
    Set (R193.Actual.RealCoords n) := {z | realCons t z∈C}

theorem finCons_continuous (t : ℝ) : Continuous (fun z : R193.Actual.RealCoords n => realCons t z) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (continuous_const : Continuous (fun _ : R193.Actual.RealCoords n => t))
  · simpa using (continuous_apply j)

theorem sectionAt_measurable {C : Set (R193.Actual.RealCoords (n+1))} (hC : MeasurableSet C) (t : ℝ) :
    MeasurableSet (sectionAt C t) := hC.preimage (finCons_continuous t).measurable

theorem sectionAt_compact {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C) (t : ℝ) :
    IsCompact (sectionAt C t) := by
  have he : sectionAt C t=(Fin.tail '' (C∩{x | x 0=t})) := by
    ext z; constructor
    · intro hz
      exact ⟨realCons t z,⟨hz,Fin.cons_zero _ _⟩,Fin.tail_cons _ _⟩
    · rintro ⟨x,⟨hx,hx0⟩,rfl⟩
      change realCons t (Fin.tail x)∈C
      change x 0=t at hx0
      rw [←hx0]; change Fin.cons (x 0) (Fin.tail x)∈C; rw [Fin.cons_self_tail]
      exact hx
  rw [he]
  exact (hC.inter_right (isClosed_eq (continuous_apply 0) continuous_const)).image
    (continuous_pi fun i => continuous_apply i.succ)

/-- Literal interpolation of true hyperplane sections of a convex body. -/
theorem sectionAt_mix {C : Set (R193.Actual.RealCoords (n+1))} (hC : Convex ℝ C)
    (s t a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    a • sectionAt C s+b • sectionAt C t⊆sectionAt C (a*s+b*t) := by
  rintro x ⟨u,⟨p,hp,rfl⟩,v,⟨q,hq,rfl⟩,rfl⟩
  have hh := hC hp hq ha hb hab
  change realCons (a*s+b*t) (a • p+b • q)∈C
  have he : realCons (a*s+b*t) (a • p+b • q)=a • realCons s p+b • realCons t q := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [realCons]
  rwa [he]

/-- Actual section volumes are log-concave by the accepted R193
Brunn–Minkowski theorem in dimension n. This is true even for sections
of zero volume. -/
theorem sectionAt_BM {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hconv : Convex ℝ C) (s t a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    volume (sectionAt C s)^a*volume (sectionAt C t)^b≤volume (sectionAt C (a*s+b*t)) :=
  R193.Actual.actual_BM_mul (sectionAt_measurable hC.measurableSet s)
    (sectionAt_measurable hC.measurableSet t) (sectionAt_measurable hC.measurableSet _)
    ha hb hab (sectionAt_mix hconv s t a b ha.le hb.le hab)

/-- The actual measure-preserving product decomposition used in the
accepted R193 geometric PL proof. -/
theorem cons_preserving : MeasurePreserving
    (fun x : ℝ×R193.Actual.RealCoords n => (Fin.cons x.1 x.2 : Fin (n+1)→ℝ))
    (volume.prod (volume:Measure (R193.Actual.RealCoords n))) volume := by
  simpa [R193.Actual.RealCoords,volume_pi,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv] using
    MeasurePreserving.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0)
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>(volume:Measure ℝ)) 0)

/-- Fubini identity for actual sections of all measurable bodies. -/
theorem sectionAt_lintegral {C : Set (R193.Actual.RealCoords (n+1))} (hC : MeasurableSet C) :
    volume C = ∫⁻ t : ℝ, volume (sectionAt C t) := by
  have hh := (cons_preserving (n:=n)).measure_preimage hC.nullMeasurableSet
  rw [←hh,Measure.prod_apply ((cons_preserving (n:=n)).measurable hC)]
  congr 1

/-- The mass of every measurable set of first-coordinate heights is exactly
the integral of actual section volumes over that set. -/
theorem sectionAt_height_mass {C : Set (R193.Actual.RealCoords (n+1))} (hC : MeasurableSet C)
    {A : Set ℝ} (hA : MeasurableSet A) :
    volume (C∩{x | x 0∈A}) = ∫⁻ t in A, volume (sectionAt C t) := by
  have hm : MeasurableSet (C∩{x | x 0∈A}) := hC.inter (hA.preimage (measurable_pi_apply 0))
  rw [sectionAt_lintegral hm,←lintegral_indicator hA]
  apply lintegral_congr
  intro t
  by_cases ht : t∈A
  · rw [indicator_of_mem ht]
    congr 1; ext z; simp [sectionAt,ht]
  · rw [indicator_of_notMem ht]
    have he : sectionAt (C∩{x | x 0∈A}) t=∅ := by ext z; simp [sectionAt,ht]
    rw [he,measure_empty]

end AcuteSets
