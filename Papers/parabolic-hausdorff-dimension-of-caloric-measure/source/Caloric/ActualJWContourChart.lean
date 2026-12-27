import Caloric.ActualJWInfinityEnergyAnchor
import Caloric.ActualJWStateTermination
/-! Actual shifted Euclidean chart for the stopped disks and their
true harmonic measure. Its exact physical metric and measure
identities give the genuine shell-growth bounds in the next
module. The shift may be chosen independently of the original
padded anchor. Source-only. -/
noncomputable section
open scoped Classical ENNReal Topology
namespace Caloric.Actual
open Set Metric MeasureTheory
open Caloric.JWFrostman
namespace JWGridSquare

def contourChart (N:ℕ)(a:ℂ):(Fin 2→ℝ)≃ₜ ℂ:=
  (gridComplexHomeomorph N).trans (jwAffineHomeomorph 1 (-a) one_ne_zero)

@[simp] theorem contourChart_apply (N:ℕ)(a:ℂ)(x:Fin 2→ℝ):
    contourChart N a x=diskCoordinate (physicalPoint N x)-a:=by
  change (1:ℝ)•gridComplexHomeomorph N x+(-a)=_
  rw [one_smul,gridComplexHomeomorph_apply,sub_eq_add_neg]

theorem contourChart_dist (N:ℕ)(a:ℂ)(x y:Fin 2→ℝ):
    dist (contourChart N a x) (contourChart N a y)=
      physicalMesh N*‖WithLp.toLp 2 (x-y)‖:=by
  rw [contourChart_apply,contourChart_apply,dist_sub_right,
    diskCoordinate.isometry.dist_eq,dist_eq_norm]
  have h:physicalPoint N x-physicalPoint N y=
    physicalMesh N•WithLp.toLp 2 (x-y):=by
    unfold physicalPoint;ext i
    change physicalMesh N*x i-physicalMesh N*y i=physicalMesh N*(x i-y i)
    ring
  rw [h,norm_smul,Real.norm_of_nonneg (physicalMesh_pos N).le]

theorem contourChart_disk (N:ℕ)(a:ℂ)(Q:JWGridSquare N)(r:ℝ):
    contourChart N a '' Q.actualDisk r=
      closedBall (contourChart N a Q.center) (physicalMesh N*r):=by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_closedBall,contourChart_dist]
    exact mul_le_mul_of_nonneg_left hx (physicalMesh_pos N).le
  · intro hz
    obtain ⟨x,rfl⟩:=(contourChart N a).surjective z
    refine ⟨x,?_,rfl⟩
    rw [mem_closedBall,contourChart_dist] at hz
    exact le_of_mul_le_mul_left hz (physicalMesh_pos N)

theorem contourChart_ball_preimage (N:ℕ)(a:ℂ)(x:Fin 2→ℝ)(t:ℝ):
    contourChart N a ⁻¹' (ball (contourChart N a x) t)=
      actualOpenBall x (t/physicalMesh N):=by
  ext y
  rw [mem_preimage,mem_ball,contourChart_dist]
  change physicalMesh N*‖WithLp.toLp 2 (y-x)‖<t↔
    ‖WithLp.toLp 2 (y-x)‖<t/physicalMesh N
  rw [lt_div_iff₀ (physicalMesh_pos N),mul_comm]

theorem contourChart_measure_image (N:ℕ)(a:ℂ)
    (μ:Measure (Fin 2→ℝ)){K:Set (Fin 2→ℝ)}(hK:MeasurableSet K):
    Measure.map (contourChart N a) μ (contourChart N a '' K)=μ K:=by
  rw [Measure.map_apply (contourChart N a).continuous.measurable
    ((contourChart N a).measurableEmbedding.measurableSet_image.mpr hK),
    Set.preimage_image_eq _ (contourChart N a).injective]

theorem contourChart_equilibrium {N:ℕ}{K:Set (Fin 2→ℝ)}
    (hK:IsCompact K)(hI:HasGridInnerBall N K)(b:ℂ)
    (hDiam:∀x∈contourChart N b '' K,∀y∈contourChart N b '' K,dist x y≤1):
    let F:=contourChart N b
    let μ:=Measure.map F (gridInfinityLaw N K)
    IsProbabilityMeasure μ∧μ (F '' K)ᶜ=0∧
      jwLogEnergy μ=jwLogMinEnergy (F '' K)∧jwLogEnergy μ≠∞:=by
  let H:=gridComplexHomeomorph N
  let T:=jwAffineHomeomorph 1 (-b) one_ne_zero
  let F:=contourChart N b
  let μ:=Measure.map F (gridInfinityLaw N K)
  have hTiso:Isometry T:=Isometry.of_dist_eq (fun x y=>by
    change dist ((1:ℝ)•x-b) ((1:ℝ)•y-b)=dist x y
    simp)
  have hTSiso:Isometry T.symm:=Isometry.of_dist_eq (fun x y=>by
    rw [←hTiso.dist_eq (T.symm x) (T.symm y),T.apply_symm_apply,T.apply_symm_apply])
  have hFH:(F: (Fin 2→ℝ)→ℂ)=T∘H:=rfl
  have hImage:F '' K=T '' (H '' K):=by rw [image_image];rfl
  have hHD:∀x∈H '' K,∀y∈H '' K,dist x y≤1:=by
    intro x hx y hy
    rw [←hTiso.dist_eq x y]
    apply hDiam
    · rw [hImage];exact mem_image_of_mem T hx
    · rw [hImage];exact mem_image_of_mem T hy
  obtain ⟨a,r,hr,hA⟩:=hI
  have hUc:IsCompact (H '' K):=hK.image H.continuous
  have hUn:(H '' K).Nonempty:=⟨a,hA (mem_ball_self hr)⟩
  obtain ⟨hE,hFin⟩:=jwInfinityLawAt_equilibrium_of_diameter_one hUc hr hA hHD
  have hMin:jwLogMinEnergy (F '' K)=jwLogMinEnergy (H '' K):=by
    rw [hImage]
    exact jwLogMinEnergy_isometry_homeomorph T hTiso hTSiso hUc hUn
  have hμ:μ=Measure.map T (jwInfinityLawAt (H '' K) a):=by
    unfold μ
    rw [gridInfinityAt_eq_law hK hr hA]
    unfold gridInfinityAt
    rw [Measure.map_map F.continuous.measurable H.symm.continuous.measurable,hFH]
    congr 1
    funext z
    change T (H (H.symm z))=T z
    rw [H.apply_symm_apply]
  letI:=gridInfinityLaw_probability hK ⟨a,r,hr,hA⟩
  have hP:IsProbabilityMeasure μ:=
    (Measure.isProbabilityMeasure_map_iff F.continuous.measurable.aemeasurable).mpr inferInstance
  have hS:μ (F '' K)ᶜ=0:=by
    unfold μ
    rw [Measure.map_apply F.continuous.measurable (hK.image F.continuous).measurableSet.compl,
      preimage_compl,Set.preimage_image_eq _ F.injective]
    exact gridInfinityLaw_supported hK
  letI:=jwInfinityLawAt_probability hUc hr hA
  have hEnergy:jwLogEnergy μ=jwLogEnergy (jwInfinityLawAt (H '' K) a):=by
    rw [hμ,jwLogEnergy_map_isometry _ hTiso]
  exact ⟨hP,hS,hEnergy.trans (hE.trans hMin.symm),by rwa [hEnergy]⟩

end JWGridSquare
#print axioms JWGridSquare.contourChart_dist
#print axioms JWGridSquare.contourChart_disk
#print axioms JWGridSquare.contourChart_ball_preimage
#print axioms JWGridSquare.contourChart_equilibrium
end Caloric.Actual
