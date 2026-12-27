import Caloric.ActualJWGridInfinityLaw
/-! Realization of true infinity-law comparison for the original
Jones--Wolff compact-cell replacement. All far finite poles follow
from the checked physical Main Lemma; the true compact restriction
weak-transfer theorem is then used and the grid law is pulled back
through its exact homeomorphism. Source-only. -/
noncomputable section
open scoped Classical ENNReal Topology
namespace Caloric.Actual
open Set Filter Metric MeasureTheory
open Caloric.JWFrostman
namespace JWGridSquare
variable {N:ℕ}

theorem gridComplex_image_eq (N:ℕ)(K:Set (Fin 2→ℝ)):
    gridComplexHomeomorph N '' K=diskCoordinate '' (physicalPoint N '' K):=by
  rw [image_image]
  congr 1
  exact funext (gridComplexHomeomorph_apply N)

theorem gridComplex_preimage_physical (N:ℕ)(K:Set (Fin 2→ℝ)):
    diskCoordinate ⁻¹' (gridComplexHomeomorph N '' K)=physicalPoint N '' K:=by
  rw [gridComplex_image_eq,Set.preimage_image_eq _ diskCoordinate.injective]

theorem jwComplexExit_grid_apply (N:ℕ)(K E:Set (Fin 2→ℝ))
    (z:ℂ)(hE:MeasurableSet E):
    jwComplexExit (gridComplexHomeomorph N '' K)ᶜ z
      (gridComplexHomeomorph N '' E)=
    harmonicMeasure (physicalPoint N '' K)ᶜ (diskCoordinate.symm z)
      (physicalPoint N '' E):=by
  unfold jwComplexExit
  rw [Measure.map_apply diskCoordinate.continuous.measurable
    ((gridComplexHomeomorph N).measurableEmbedding.measurableSet_image.mpr hE),
    preimage_compl,gridComplex_preimage_physical,gridComplex_preimage_physical]

theorem cellAffine_far_inverse (Q:JWGridSquare N){R:ℝ}(hR:0<R)
    {z:ℂ}(hz:‖physicalPoint N Q.center‖+R*Q.side/2<‖z‖):
    ‖(Q.cellAffine R hR).symm (diskCoordinate.symm z)‖>1/2:=by
  let A:=Q.cellAffine R hR
  let u:=A.symm (diskCoordinate.symm z)
  have hD:0<R*Q.side:=mul_pos hR Q.side_pos
  have he:diskCoordinate.symm z=(R*Q.side)•u+physicalPoint N Q.center:=
    (A.apply_symm_apply (diskCoordinate.symm z)).symm
  have h:=norm_add_le ((R*Q.side)•u) (physicalPoint N Q.center)
  rw [←he,norm_smul,Real.norm_eq_abs,abs_of_pos hD] at h
  have hz' : ‖(diskCoordinate.symm z)‖=‖z‖:=diskCoordinate.symm.norm_map z
  rw [hz'] at h
  change 1/2<‖u‖
  by_contra! hn
  have hh:=mul_le_mul_of_nonneg_left hn hD.le
  linarith

theorem gridInfinity_main_replacement
    {ε:ℝ}(hε:0<ε)(hε1:ε≤1):
    ∃R₀:ℝ,8≤R₀∧∀R≥R₀,∀{N k:ℕ},R≤k→∀(Q:JWGridSquare N)
      {K G:Set (Fin 2→ℝ)},IsCompact K→K.Nonempty→IsCompact G→
      K⊆Q.closedSquare 0→G⊆(Q.expanded k)ᶜ→
      (0<jwLogCapacity (Q.normalizedPoint '' K))→
      let C:=jwLogCapacity (Q.normalizedPoint '' K)
      let B:=Q.actualDisk (jwReplacementRadius (Q.unitSide:ℝ) C (1+ε))
      HasGridInnerBall N (K∪G)→HasGridInnerBall N (B∪G)→
      ((gridInfinityLaw N (K∪G)).restrict G≤(gridInfinityLaw N (B∪G)).restrict G)∧
      (1/16:ℝ)*(gridInfinityLaw N (K∪G) K).toReal≤
        (gridInfinityLaw N (B∪G) B).toReal:=by
  obtain ⟨R₀,hR₀,H⟩:=jw_actual_cell_physical_replacement hε hε1
  refine ⟨R₀,hR₀,?_⟩
  intro R hRR N k hRk Q K G hK hKN hG hKQ hGQ hC
  let C:=jwLogCapacity (Q.normalizedPoint '' K)
  let r:=jwReplacementRadius (Q.unitSide:ℝ) C (1+ε)
  let B:=Q.actualDisk r
  let F:=gridComplexHomeomorph N
  let P:=physicalPoint N
  change HasGridInnerBall N (K∪G)→HasGridInnerBall N (B∪G)→
    ((gridInfinityLaw N (K∪G)).restrict G≤(gridInfinityLaw N (B∪G)).restrict G)∧
      (1/16:ℝ)*(gridInfinityLaw N (K∪G) K).toReal≤
        (gridInfinityLaw N (B∪G) B).toReal
  intro hInnerK hInnerB
  have hR:0<R:=by linarith
  let A:=Q.cellAffine R hR
  have hu:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  have hC1:C≤3/4:=by
    apply jw_half_square_capacity_upper
    rintro x ⟨y,hy,rfl⟩
    exact normalizedPoint_in_half_square Q (hKQ hy)
  have hr:0<r:=jwReplacementRadius_pos hu hC
  have hrS:r<(Q.unitSide:ℝ)/2:=
    (jwReplacementRadius_small hu hC.le (by linarith) (by linarith)).trans_lt (by linarith)
  have hBc:IsCompact B:=Q.actualDisk_isCompact r
  have hBSub:B⊆Q.cell:=actualDisk_subset_cell hrS
  have hKDS:Disjoint K G:=by
    apply Set.disjoint_left.mpr
    intro x hxK hxG
    -- The normalized physical chart places K in the small ball and G outside unit radius.
    have ha:=Q.unitCellMap_small hR (hKQ hxK)
    have hb:=Q.unitCellMap_far hR hRk (hGQ hxG)
    have h1:1/R≤1:= (div_le_iff₀ hR).mpr (by linarith)
    exact hb (closedBall_subset_closedBall h1 ha)
  have hBDS:Disjoint B G:=by
    apply Set.disjoint_left.mpr
    intro x hxB hxG
    exact hGQ hxG (cell_subset_expanded Q k (hBSub hxB))
  have hAG:Disjoint (F '' K) (F '' G):=Set.disjoint_image_of_injective F.injective hKDS
  have hBG:Disjoint (F '' B) (F '' G):=Set.disjoint_image_of_injective F.injective hBDS
  obtain ⟨a,s,hs,hAInner⟩:=hInnerK
  obtain ⟨b,t,ht,hBInner⟩:=hInnerB
  rw [gridInfinityAt_eq_law (hK.union hG) hs hAInner,
    gridInfinityAt_eq_law (hBc.union hG) ht hBInner]
  have hInnerOld:ball a s⊆F '' K∪F '' G:=by simpa [F,image_union] using hAInner
  have hInnerNew:ball b t⊆F '' B∪F '' G:=by simpa [F,image_union] using hBInner
  obtain ⟨hSelected,hOther⟩:=H R hRR hRk Q hK hKN hG hKQ hGQ hC
  change (∀z∈jwOutsideDomain (Q.unitCellMap R '' G) (1/2),
    (1/16:ℝ)*jwHitProb (jwGlobalDomain (P '' K) (P '' G)) (P '' K) (A z)≤
      jwHitProb (jwGlobalDomain (P '' B) (P '' G)) (P '' B) (A z)) at hSelected
  change (∀E:Set (Fin 2→ℝ),MeasurableSet E→E⊆G→
      ∀z∈jwOutsideDomain (Q.unitCellMap R '' G) (1/2),
      jwHitProb (jwGlobalDomain (P '' K) (P '' G)) (P '' E) (A z)≤
        jwHitProb (jwGlobalDomain (P '' B) (P '' G)) (P '' E) (A z)) at hOther
  have hLocal:∀z:ℂ,‖physicalPoint N Q.center‖+R*Q.side/2<‖z‖→
      z∉F '' K∪F '' G→z∉F '' B∪F '' G→
      (jwComplexExit (F '' K∪F '' G)ᶜ z).restrict (F '' G)≤
        (jwComplexExit (F '' B∪F '' G)ᶜ z).restrict (F '' G)∧
      (1/16:ℝ)*(jwComplexExit (F '' K∪F '' G)ᶜ z).real (F '' K)≤
        (jwComplexExit (F '' B∪F '' G)ᶜ z).real (F '' B):=by
    intro z hz hzK hzB
    let u:=A.symm (diskCoordinate.symm z)
    have huN:1/2<‖u‖:=Q.cellAffine_far_inverse hR hz
    have hAeq:A u=diskCoordinate.symm z:=A.apply_symm_apply _
    have huOut:u∈jwOutsideDomain (Q.unitCellMap R '' G) (1/2):=by
      apply Set.mem_compl
      rintro (hu|hu)
      · have hNu:‖u‖≤1/2:=by simpa [mem_closedBall,dist_zero_right] using hu
        linarith
      · have he:=Q.cellAffine_preimage_physicalImage hR G
        have hPhys:A u∈P '' G:=by rwa [←he] at hu
        obtain ⟨x,hx,he⟩:=hPhys
        apply hzK
        have hh:=congrArg diskCoordinate he
        rw [hAeq,diskCoordinate.apply_symm_apply] at hh
        exact Or.inr ⟨x,hx,(gridComplexHomeomorph_apply N x).trans hh⟩
    have hOldO:IsOpen (P '' (K∪G))ᶜ:=
      ((hK.union hG).image (physicalPoint_continuous N)).isClosed.isOpen_compl
    have hNewO:IsOpen (P '' (B∪G))ᶜ:=
      ((hBc.union hG).image (physicalPoint_continuous N)).isClosed.isOpen_compl
    constructor
    · apply Measure.le_iff.mpr
      intro E hE
      let J:=F ⁻¹' (E∩F '' G)
      have hJ:MeasurableSet J:=(hE.inter (hG.image F.continuous).measurableSet).preimage
        F.continuous.measurable
      have hJG:J⊆G:=by
        intro x hx
        obtain ⟨y,hy,he⟩:=hx.2
        exact F.injective he ▸ hy
      have hImage:F '' J=E∩F '' G:=F.surjective.image_preimage _
      rw [Measure.restrict_apply hE,Measure.restrict_apply hE,←hImage,
        ←image_union,←image_union,jwComplexExit_grid_apply N _ _ z hJ,
        jwComplexExit_grid_apply N _ _ z hJ]
      have h:=hOther J hJ hJG u huOut
      rw [hAeq] at h
      unfold jwHitProb jwGlobalDomain at h
      rw [←image_union,←image_union] at h
      letI:=harmonicMeasure_finite hOldO (diskCoordinate.symm z)
      letI:=harmonicMeasure_finite hNewO (diskCoordinate.symm z)
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h
    · rw [←image_union,←image_union]
      change (1/16:ℝ)*(jwComplexExit (F '' (K∪G))ᶜ z (F '' K)).toReal≤
        (jwComplexExit (F '' (B∪G))ᶜ z (F '' B)).toReal
      rw [jwComplexExit_grid_apply N _ _ z hK.measurableSet,
        jwComplexExit_grid_apply N _ _ z hBc.measurableSet]
      have h:=hSelected u huOut
      rw [hAeq] at h
      unfold jwHitProb jwGlobalDomain at h
      rwa [←image_union,←image_union] at h
  obtain ⟨hMono,hSel⟩:=jwInfinity_replacement_compare
    (hK.image F.continuous) (hBc.image F.continuous) (hG.image F.continuous)
    hAG hBG hs ht hInnerOld hInnerNew
    (‖physicalPoint N Q.center‖+R*Q.side/2) (1/16) hLocal
  change ((gridInfinityAt N (K∪G) a).restrict G≤
      (gridInfinityAt N (B∪G) b).restrict G)∧_
  constructor
  · apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.restrict_apply hE,Measure.restrict_apply hE,
      gridInfinityAt_apply_image _ _ _ (hE.inter hG.measurableSet),
      gridInfinityAt_apply_image _ _ _ (hE.inter hG.measurableSet),image_union,image_union]
    have hEImage:MeasurableSet (F '' (E∩G)):=
      F.measurableEmbedding.measurableSet_image.mpr (hE.inter hG.measurableSet)
    have hSub:F '' (E∩G)⊆F '' G:=image_mono inter_subset_right
    have h:=Measure.le_iff.mp hMono (F '' (E∩G)) hEImage
    rwa [Measure.restrict_apply hEImage,Measure.restrict_apply hEImage,
      inter_eq_left.mpr hSub] at h
  · rw [gridInfinityAt_apply_image _ _ _ hK.measurableSet,
      gridInfinityAt_apply_image _ _ _ hBc.measurableSet,image_union,image_union]
    exact hSel

end JWGridSquare
#print axioms JWGridSquare.gridInfinity_main_replacement
end Caloric.Actual
