import Caloric.ActualJWGridInfinityReplacement
import Caloric.ActualJWHarmonicMonotone
/-! Genuine actual monotonicity at infinity for deleting a finite
separated compact part of the obstacle. Both old and surviving
compact contain actual interior balls; actual finite-pole path
monotonicity and the checked separated weak transfer suffice.
In particular no unidentified equilibrium monotonicity is assumed.
Source-only. -/
noncomputable section
open scoped Classical ENNReal Topology
namespace Caloric.Actual
open Set Filter Metric MeasureTheory
namespace JWGridSquare
variable {N:ℕ}

theorem gridInfinity_deletion_order
    {D G:Set (Fin 2→ℝ)}(hD:IsCompact D)(hG:IsCompact G)
    (hDis:Disjoint D G)(hInner:HasGridInnerBall N G):
    (gridInfinityLaw N (D∪G)).restrict G≤gridInfinityLaw N G:=by
  let F:=gridComplexHomeomorph N
  let P:=physicalPoint N
  obtain ⟨a,s,hs,hA⟩:=hInner
  have hOldInner:ball a s⊆F '' (D∪G):=
    hA.trans (image_mono subset_union_right)
  rw [gridInfinityAt_eq_law (hD.union hG) hs hOldInner,
    gridInfinityAt_eq_law hG hs hA]
  have hFDis:Disjoint (F '' D) (F '' G):=Set.disjoint_image_of_injective F.injective hDis
  have hGInner:ball a s⊆(∅:Set ℂ)∪F '' G:=by rw [empty_union];exact hA
  have hKInner:ball a s⊆F '' D∪F '' G:=by simpa [F,image_union] using hOldInner
  have hLocal:∀z:ℂ,0<‖z‖→
      z∉F '' D∪F '' G→z∉(∅:Set ℂ)∪F '' G→
      (jwComplexExit (F '' D∪F '' G)ᶜ z).restrict (F '' G)≤
        (jwComplexExit ((∅:Set ℂ)∪F '' G)ᶜ z).restrict (F '' G)∧
      (0:ℝ)*(jwComplexExit (F '' D∪F '' G)ᶜ z).real (F '' D)≤
        (jwComplexExit ((∅:Set ℂ)∪F '' G)ᶜ z).real (∅:Set ℂ):=by
    intro z hz hzOld hzNew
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
      rw [Measure.restrict_apply hE,Measure.restrict_apply hE,
        ←hImage,empty_union,←image_union,jwComplexExit_grid_apply N _ _ z hJ,
        jwComplexExit_grid_apply N _ _ z hJ]
      exact harmonicMeasure_obstacle_deletion_mono
        ((hD.union hG).image (physicalPoint_continuous N)).isClosed
        (hG.image (physicalPoint_continuous N)).isClosed
        (image_mono subset_union_right) (diskCoordinate.symm z)
        (physicalPoint_image_measurable N hJ) (image_mono hJG)
    · simp
  obtain ⟨hMono,_⟩:=jwInfinity_replacement_compare
    (hD.image F.continuous) (isCompact_empty: IsCompact (∅:Set ℂ))
    (hG.image F.continuous) hFDis (empty_disjoint _) hs hs
    hKInner hGInner 0 0 hLocal
  rw [empty_union] at hMono
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.restrict_apply hE,gridInfinityAt_apply_image _ _ _ (hE.inter hG.measurableSet),
    gridInfinityAt_apply_image _ _ _ hE,image_union]
  have hEI:MeasurableSet (F '' (E∩G)):=
    F.measurableEmbedding.measurableSet_image.mpr (hE.inter hG.measurableSet)
  have hSub:F '' (E∩G)⊆F '' G:=image_mono inter_subset_right
  have h:=Measure.le_iff.mp hMono (F '' (E∩G)) hEI
  rw [Measure.restrict_apply hEI,Measure.restrict_apply hEI,inter_eq_left.mpr hSub] at h
  exact h.trans (measure_mono (image_mono inter_subset_left))

end JWGridSquare
#print axioms JWGridSquare.gridInfinity_deletion_order
end Caloric.Actual
