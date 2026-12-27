import Caloric.ActualJWCellUnitChart
import Caloric.ActualJWHarmonicScale
/-! True positive similarity transfers the normalized local Main
Lemma back to physical Jones–Wolff cells, even for arbitrary
initial compact pieces and all Borel parts of the unchanged
obstacle. The outside pole condition is explicit. Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open Caloric.JWFrostman
namespace JWGridSquare
variable {N:ℕ}

def physicalHomeomorph (N:ℕ):(Fin 2→ℝ)≃ₜ PlaneParam 2:=
  (PiLp.homeomorph 2 (fun _:Fin 2=>ℝ)).symm.trans
    (jwAffineHomeomorph (physicalMesh N) 0 (physicalMesh_pos N).ne')

@[simp] theorem physicalHomeomorph_apply (N:ℕ)(x:Fin 2→ℝ):
    physicalHomeomorph N x=physicalPoint N x:=by
  simp [physicalHomeomorph,physicalPoint,jwAffineHomeomorph]
  rfl

theorem physicalPoint_image_measurable (N:ℕ){H:Set (Fin 2→ℝ)}
    (hH:MeasurableSet H):MeasurableSet (physicalPoint N '' H):=by
  have hf:(physicalHomeomorph N : (Fin 2→ℝ)→PlaneParam 2)=physicalPoint N:=
    funext (physicalHomeomorph_apply N)
  rw [←hf]
  exact (physicalHomeomorph N).measurableEmbedding.measurableSet_image.mpr hH

def cellAffine (Q:JWGridSquare N)(R:ℝ)(hR:0<R):PlaneParam 2≃ₜ PlaneParam 2:=
  jwAffineHomeomorph (R*Q.side) (physicalPoint N Q.center)
    (mul_pos hR Q.side_pos).ne'

theorem cellAffine_unitCellMap (Q:JWGridSquare N){R:ℝ}(hR:0<R)(x:Fin 2→ℝ):
    Q.cellAffine R hR (Q.unitCellMap R x)=physicalPoint N x:=by
  have hD:0<R*Q.side:=mul_pos hR Q.side_pos
  unfold cellAffine unitCellMap
  rw [jwAffineHomeomorph_apply,smul_smul]
  have h:(R*Q.side)*(1/(R*Q.side))=1:=by field_simp [Q.side_pos.ne',hR.ne']
  rw [h,one_smul,sub_add_cancel]

theorem cellAffine_preimage_physicalImage (Q:JWGridSquare N){R:ℝ}(hR:0<R)
    (H:Set (Fin 2→ℝ)):
    Q.cellAffine R hR ⁻¹' (physicalPoint N '' H)=Q.unitCellMap R '' H:=by
  ext z
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,(Q.cellAffine R hR).injective
      ((Q.cellAffine_unitCellMap hR x).trans h)⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(Q.cellAffine_unitCellMap hR x).symm⟩

theorem cellAffine_hitProb (Q:JWGridSquare N){R:ℝ}(hR:0<R)
    {D E:Set (PlaneParam 2)}(hD:IsOpen D)(hE:MeasurableSet E)
    (z:PlaneParam 2):
    jwHitProb D E (Q.cellAffine R hR z)=
      jwHitProb ((Q.cellAffine R hR) ⁻¹' D)
        ((Q.cellAffine R hR) ⁻¹' E) z:=by
  have h:=jw_harmonicMeasure_affine_positive hD (physicalPoint N Q.center) z
    (mul_pos hR Q.side_pos)
  have hA:(Q.cellAffine R hR : PlaneParam 2→PlaneParam 2)=
      fun y=>physicalPoint N Q.center+(R*Q.side)•y:=by
    funext y;simp [cellAffine,add_comm]
  rw [←hA] at h
  have hAz:=congrFun hA z
  rw [←hAz] at h
  unfold jwHitProb
  rw [←h,Measure.map_apply (Q.cellAffine R hR).continuous.measurable hE]

/-- Actual cell replacement for arbitrary compact pieces, including
the original initial compacts as well as unions of actual disks.
No local analytic estimate remains as a premise. -/
theorem jw_actual_cell_physical_replacement
    {ε:ℝ}(hε:0<ε)(hε1:ε≤1):
    ∃R₀:ℝ,8≤R₀∧∀R≥R₀,∀{N k:ℕ},R≤k→∀(Q:JWGridSquare N)
      {K G:Set (Fin 2→ℝ)},IsCompact K→K.Nonempty→IsCompact G→
      K⊆Q.closedSquare 0→G⊆(Q.expanded k)ᶜ→
      (0<jwLogCapacity (Q.normalizedPoint '' K))→
      let C:=jwLogCapacity (Q.normalizedPoint '' K)
      let B:=Q.actualDisk (jwReplacementRadius (Q.unitSide:ℝ) C (1+ε))
      let H:=physicalPoint N
      let A:=fun z:PlaneParam 2=>(R*Q.side)•z+H Q.center
      let D:=jwOutsideDomain (Q.unitCellMap R '' G) (1/2)
      (∀z∈D,
        (1/16:ℝ)*jwHitProb (jwGlobalDomain (H '' K) (H '' G)) (H '' K) (A z)≤
          jwHitProb (jwGlobalDomain (H '' B) (H '' G)) (H '' B) (A z))∧
      (∀E:Set (Fin 2→ℝ),MeasurableSet E→E⊆G→∀z∈D,
        jwHitProb (jwGlobalDomain (H '' K) (H '' G)) (H '' E) (A z)≤
          jwHitProb (jwGlobalDomain (H '' B) (H '' G)) (H '' E) (A z)):=by
  obtain ⟨R₀,hR₀,hh⟩:=jw_actual_unit_replacement_large hε hε1
  refine ⟨R₀,hR₀,?_⟩
  intro R hR N k hRk Q K G hK hKN hG hKSub hGSub hC
  have hp:0<R:=lt_of_lt_of_le (by norm_num) (hR₀.trans hR)
  let C:=jwLogCapacity (Q.normalizedPoint '' K)
  let b:=jwReplacementRadius (Q.unitSide:ℝ) C (1+ε)
  let B:=Q.actualDisk b
  let H:=physicalPoint N
  let F:=Q.unitCellMap R
  let A:=Q.cellAffine R hp
  have hC1:C≤3/4:=by
    apply jw_half_square_capacity_upper
    rintro x ⟨y,hy,rfl⟩
    exact normalizedPoint_in_half_square Q (hKSub hy)
  have hKCap:jwLogCapacity (F '' K)=(2/R)*C:=
    Q.unitCellMap_compact_capacity (by linarith) hK hKN hKSub
  have hKSmall:F '' K⊆closedBall 0 (1/R):=by
    rintro x ⟨y,hy,rfl⟩
    exact Q.unitCellMap_small hp (hKSub hy)
  have hGFar:F '' G⊆(closedBall 0 1)ᶜ:=by
    rintro x ⟨y,hy,rfl⟩
    exact Q.unitCellMap_far hp hRk (hGSub hy)
  have hBE:F '' B=closedBall 0 (C^(1+ε)/(4*R)):=by
    rw [show B=Q.actualDisk b from rfl,Q.unitCellMap_actualDisk hp]
    congr 1
    unfold b jwReplacementRadius
    have hS:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
    field_simp
    <;> ring
  have hKc:IsCompact (H '' K):=hK.image (physicalPoint_continuous N)
  have hGc:IsCompact (H '' G):=hG.image (physicalPoint_continuous N)
  have hBc:IsCompact (H '' B):=(Q.actualDisk_isCompact b).image (physicalPoint_continuous N)
  have hOldOpen:IsOpen (jwGlobalDomain (H '' K) (H '' G)):=
    (hKc.isClosed.union hGc.isClosed).isOpen_compl
  have hNewOpen:IsOpen (jwGlobalDomain (H '' B) (H '' G)):=
    (hBc.isClosed.union hGc.isClosed).isOpen_compl
  have hOldDom:A ⁻¹' jwGlobalDomain (H '' K) (H '' G)=jwGlobalDomain (F '' K) (F '' G):=by
    dsimp [A,H,F]
    simp only [jwGlobalDomain,preimage_compl,preimage_union,
      Q.cellAffine_preimage_physicalImage hp]
  have hNewDom:A ⁻¹' jwGlobalDomain (H '' B) (H '' G)=jwGlobalDomain (F '' B) (F '' G):=by
    dsimp [A,H,F]
    simp only [jwGlobalDomain,preimage_compl,preimage_union,
      Q.cellAffine_preimage_physicalImage hp]
  obtain ⟨hMain,hMono⟩:=hh R hR (hK.image (Q.unitCellMap_continuous R))
    (hKN.image F) (hG.image (Q.unitCellMap_continuous R)).isClosed hC hC1
    hKCap hKSmall hGFar
  change (∀z∈jwOutsideDomain (F '' G) (1/2),
    (1/16:ℝ)*jwHitProb (jwGlobalDomain (H '' K) (H '' G)) (H '' K) (A z)≤
      jwHitProb (jwGlobalDomain (H '' B) (H '' G)) (H '' B) (A z))∧
      (∀E:Set (Fin 2→ℝ),MeasurableSet E→E⊆G→∀z∈jwOutsideDomain (F '' G) (1/2),
        jwHitProb (jwGlobalDomain (H '' K) (H '' G)) (H '' E) (A z)≤
          jwHitProb (jwGlobalDomain (H '' B) (H '' G)) (H '' E) (A z))
  rw [←hBE] at hMain hMono
  constructor
  · intro z hz
    rw [Q.cellAffine_hitProb hp hOldOpen hKc.measurableSet,
      Q.cellAffine_hitProb hp hNewOpen hBc.measurableSet,
      hOldDom,hNewDom,Q.cellAffine_preimage_physicalImage hp,
      Q.cellAffine_preimage_physicalImage hp]
    exact hMain z hz
  · intro E hE hEG z hz
    have hFE:MeasurableSet (F '' E):=by
      rw [←Q.cellAffine_preimage_physicalImage hp]
      exact (physicalPoint_image_measurable N hE).preimage A.continuous.measurable
    rw [Q.cellAffine_hitProb hp hOldOpen (physicalPoint_image_measurable N hE),
      Q.cellAffine_hitProb hp hNewOpen (physicalPoint_image_measurable N hE),
      hOldDom,hNewDom,Q.cellAffine_preimage_physicalImage hp]
    exact hMono (F '' E) hFE (image_mono hEG) z hz

end JWGridSquare
#print axioms JWGridSquare.cellAffine_hitProb
#print axioms JWGridSquare.jw_actual_cell_physical_replacement
end Caloric.Actual
