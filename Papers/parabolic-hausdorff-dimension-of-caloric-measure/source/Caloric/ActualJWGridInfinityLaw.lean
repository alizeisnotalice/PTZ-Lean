import Caloric.ActualJWCellPhysicalReplacement
import Caloric.ActualJWInfinityEnergyScaling
import Caloric.ActualJWInfinityReplacementTransfer
/-! Genuine actual harmonic measure at infinity on minimum-grid
coordinates, independent of the arbitrary available interior anchor.
The pullback is through an actual Euclidean/complex affine chart;
finite energy is for the physical Euclidean pushforward. Source-only. -/
noncomputable section
open scoped Classical ENNReal Topology
namespace Caloric.Actual
open Set Filter Metric MeasureTheory
open Caloric.JWFrostman
namespace JWGridSquare

def gridComplexHomeomorph (N:ℕ):(Fin 2→ℝ)≃ₜ ℂ:=
  (physicalHomeomorph N).trans diskCoordinate.toHomeomorph

@[simp] theorem gridComplexHomeomorph_apply (N:ℕ)(x:Fin 2→ℝ):
    gridComplexHomeomorph N x=diskCoordinate (physicalPoint N x):=by
  simp [gridComplexHomeomorph]

def HasGridInnerBall (N:ℕ)(K:Set (Fin 2→ℝ)):Prop:=
  ∃a:ℂ,∃r>0,ball a r⊆gridComplexHomeomorph N '' K

def gridInfinityAt (N:ℕ)(K:Set (Fin 2→ℝ))(a:ℂ):Measure (Fin 2→ℝ):=
  Measure.map (gridComplexHomeomorph N).symm
    (jwInfinityLawAt (gridComplexHomeomorph N '' K) a)

/-- The no-interior case is assigned zero, and is never used for
a nonempty valid disk state or a padded initial class. -/
def gridInfinityLaw (N:ℕ)(K:Set (Fin 2→ℝ)):Measure (Fin 2→ℝ):=
  if h:HasGridInnerBall N K then gridInfinityAt N K (Classical.choose h) else 0

theorem gridInfinityAt_eq_law {N:ℕ}{K:Set (Fin 2→ℝ)}(hK:IsCompact K)
    {a:ℂ}{r:ℝ}(hr:0<r)(hA:ball a r⊆gridComplexHomeomorph N '' K):
    gridInfinityLaw N K=gridInfinityAt N K a:=by
  have h:HasGridInnerBall N K:=⟨a,r,hr,hA⟩
  unfold gridInfinityLaw
  rw [dif_pos h]
  obtain ⟨s,hs,hS⟩:=Classical.choose_spec h
  unfold gridInfinityAt
  rw [jwInfinityLawAt_anchor_independent
    (hK.image (gridComplexHomeomorph N).continuous) hs hr hS hA]

theorem gridInfinityAt_apply_image {N:ℕ}(K E:Set (Fin 2→ℝ))(a:ℂ)
    (hE:MeasurableSet E):
    gridInfinityAt N K a E=jwInfinityLawAt (gridComplexHomeomorph N '' K) a
      (gridComplexHomeomorph N '' E):=by
  unfold gridInfinityAt
  rw [Measure.map_apply (gridComplexHomeomorph N).symm.continuous.measurable hE]
  congr 1
  ext z
  constructor
  · intro h
    exact ⟨(gridComplexHomeomorph N).symm z,h,(gridComplexHomeomorph N).apply_symm_apply z⟩
  · rintro ⟨x,hx,rfl⟩
    change (gridComplexHomeomorph N).symm ((gridComplexHomeomorph N) x)∈E
    rwa [(gridComplexHomeomorph N).symm_apply_apply]

theorem gridInfinityLaw_supported {N:ℕ}{K:Set (Fin 2→ℝ)}(hK:IsCompact K):
    gridInfinityLaw N K Kᶜ=0:=by
  by_cases h:HasGridInnerBall N K
  · obtain ⟨a,r,hr,hA⟩:=h
    rw [gridInfinityAt_eq_law hK hr hA,gridInfinityAt_apply_image K Kᶜ a hK.measurableSet.compl]
    have hEq:gridComplexHomeomorph N '' Kᶜ=(gridComplexHomeomorph N '' K)ᶜ:=by
      exact Set.image_compl_eq (gridComplexHomeomorph N).bijective
    rw [hEq]
    exact jwInfinityLawAt_supported (hK.image (gridComplexHomeomorph N).continuous) a
  · simp [gridInfinityLaw,h]

theorem gridInfinityLaw_probability {N:ℕ}{K:Set (Fin 2→ℝ)}
    (hK:IsCompact K)(h:HasGridInnerBall N K):IsProbabilityMeasure (gridInfinityLaw N K):=by
  obtain ⟨a,r,hr,hA⟩:=h
  rw [gridInfinityAt_eq_law hK hr hA]
  unfold gridInfinityAt
  letI:=jwInfinityLawAt_probability (hK.image (gridComplexHomeomorph N).continuous) hr hA
  exact (Measure.isProbabilityMeasure_map_iff
    (gridComplexHomeomorph N).symm.continuous.measurable.aemeasurable).mpr inferInstance

theorem gridInfinityLaw_physical_energy {N:ℕ}{K:Set (Fin 2→ℝ)}
    (hK:IsCompact K)(h:HasGridInnerBall N K):
    jwLogEnergy (Measure.map (physicalPoint N) (gridInfinityLaw N K))≠∞:=by
  obtain ⟨a,r,hr,hA⟩:=h
  rw [gridInfinityAt_eq_law hK hr hA]
  unfold gridInfinityAt
  rw [Measure.map_map (physicalPoint_continuous N).measurable
    (gridComplexHomeomorph N).symm.continuous.measurable]
  have hEq:physicalPoint N∘(gridComplexHomeomorph N).symm=diskCoordinate.symm:=by
    funext z
    apply diskCoordinate.injective
    have h:diskCoordinate (physicalPoint N ((gridComplexHomeomorph N).symm z))=z:=by
      rw [←gridComplexHomeomorph_apply]
      exact (gridComplexHomeomorph N).apply_symm_apply z
    simpa using h
  rw [hEq]
  letI:=jwInfinityLawAt_probability (hK.image (gridComplexHomeomorph N).continuous) hr hA
  rw [jwLogEnergy_map_isometry _ diskCoordinate.symm.isometry]
  exact jwInfinityLawAt_finite_energy (hK.image (gridComplexHomeomorph N).continuous) hr hA

theorem physicalPoint_actualDisk {N:ℕ}(Q:JWGridSquare N)(r:ℝ):
    physicalPoint N '' Q.actualDisk r=
      closedBall (physicalPoint N Q.center) (physicalMesh N*r):=by
  have hm:=physicalMesh_pos N
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_eq_norm]
    have hh:physicalPoint N x-physicalPoint N Q.center=
      physicalMesh N•WithLp.toLp 2 (x-Q.center):=by
      unfold physicalPoint;ext i
      change physicalMesh N*x i-physicalMesh N*Q.center i=
        physicalMesh N*(x i-Q.center i)
      ring
    rw [hh,norm_smul,Real.norm_eq_abs,abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left hx hm.le
  · intro hz
    let x:Fin 2→ℝ:=(physicalHomeomorph N).symm z
    have he:physicalPoint N x=z:=by rw [←physicalHomeomorph_apply];exact
      (physicalHomeomorph N).apply_symm_apply z
    refine ⟨x,?_,he⟩
    have hh:physicalPoint N x-physicalPoint N Q.center=
      physicalMesh N•WithLp.toLp 2 (x-Q.center):=by
      unfold physicalPoint;ext i
      change physicalMesh N*x i-physicalMesh N*Q.center i=
        physicalMesh N*(x i-Q.center i)
      ring
    rw [←he,mem_closedBall,dist_eq_norm,hh,norm_smul,Real.norm_eq_abs,abs_of_pos hm] at hz
    exact le_of_mul_le_mul_left hz hm

theorem actualDisk_gridInner {N:ℕ}{K:Set (Fin 2→ℝ)}(Q:JWGridSquare N)
    {r:ℝ}(hr:0<r)(hK:Q.actualDisk r⊆K):HasGridInnerBall N K:=by
  refine ⟨diskCoordinate (physicalPoint N Q.center),physicalMesh N*r,
    mul_pos (physicalMesh_pos N) hr,?_⟩
  intro z hz
  have hx:diskCoordinate.symm z∈closedBall (physicalPoint N Q.center) (physicalMesh N*r):=by
    rw [mem_closedBall]
    rw [←diskCoordinate.isometry.dist_eq,diskCoordinate.apply_symm_apply]
    exact (mem_ball.mp hz).le
  rw [←physicalPoint_actualDisk] at hx
  obtain ⟨x,hx,he⟩:=hx
  refine ⟨x,hK hx,?_⟩
  rw [gridComplexHomeomorph_apply,he,diskCoordinate.apply_symm_apply]

end JWGridSquare
#print axioms JWGridSquare.gridInfinityLaw_supported
#print axioms JWGridSquare.gridInfinityLaw_probability
#print axioms JWGridSquare.gridInfinityLaw_physical_energy
#print axioms JWGridSquare.actualDisk_gridInner
end Caloric.Actual
