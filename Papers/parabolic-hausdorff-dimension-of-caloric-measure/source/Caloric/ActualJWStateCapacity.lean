import Caloric.ActualJWCellCapacity
import Caloric.ActualJWCapacityNull
/-! The actual local radius rule is available at every genuinely
heavy selected square of a finite-energy physical exit measure.
A nonzero actual mass in its compact piece forces positive
capacity; physical contraction and the exact normalized capacity
give the positive radius strictly inside that ownership square.
Source-only candidate. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open Caloric.JWFrostman JWGridSquare

theorem JWGridSquare.physicalPoint_injective (N:ℕ):
    Function.Injective (physicalPoint N):=by
  intro x y he
  funext i
  have hh:=congrArg (fun z:PlaneParam 2=>z i) he
  change physicalMesh N*x i=physicalMesh N*y i at hh
  exact (mul_left_cancel₀ (physicalMesh_pos N).ne') hh

namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

theorem actualObstacle_compact (C:JWStoppingState N k O A):
    IsCompact C.actualObstacle:=obstacle_isCompact C.active C.radius

/-- The positive current mass on Q is truly carried by its
compact closed-square part of the represented disk obstacle. -/
theorem heavy_compact_piece_mass_pos
    (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))
    (hSupp:μ C.actualObstacleᶜ=0)
    {M:ℝ}(hM:0<M){Q:JWGridSquare N}(hQ:C.heavy μ M Q):
    0<μ (C.actualObstacle∩Q.closedSquare 0):=by
  have hPos:0<(μ Q.cell).toReal:=(mul_pos hM Q.side_pos).trans_le hQ.2
  have hPos':0<μ Q.cell:=by
    by_contra H
    have hz:μ Q.cell=0:=le_antisymm (le_of_not_gt H) bot_le
    simp [hz] at hPos
  have hR:μ.restrict C.actualObstacle=μ:=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hSupp)
  have hh:μ Q.cell=μ (Q.cell∩C.actualObstacle):=by
    conv_lhs=>rw [←hR,Measure.restrict_apply Q.cell_measurable]
  have hSub:Q.cell∩C.actualObstacle⊆C.actualObstacle∩Q.closedSquare 0:=
    fun _ hx=>⟨hx.2,expanded_subset_closed Q 0 hx.1⟩
  rw [hh] at hPos'
  exact hPos'.trans_le (measure_mono hSub)

theorem heavy_physical_piece_mass_pos
    (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))
    (hSupp:μ C.actualObstacleᶜ=0)
    {M:ℝ}(hM:0<M){Q:JWGridSquare N}(hQ:C.heavy μ M Q):
    0<Measure.map (physicalPoint N) μ (Q.physicalCompact C.actualObstacle):=by
  let K:=C.actualObstacle∩Q.closedSquare 0
  have hK:IsCompact K:=C.actualObstacle_compact.inter_right (Q.closedSquare_isCompact 0).isClosed
  have hImg:IsCompact (Q.physicalCompact C.actualObstacle):=
    hK.image (physicalPoint_continuous N)
  rw [Measure.map_apply (physicalPoint_continuous N).measurable hImg.measurableSet,
    show Q.physicalCompact C.actualObstacle=physicalPoint N '' K from rfl,
    (physicalPoint_injective N).preimage_image]
  exact C.heavy_compact_piece_mass_pos μ hSupp hM hQ

theorem heavy_side_le_half
    (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))[IsProbabilityMeasure μ]
    {M:ℝ}(hM:2≤M){Q:JWGridSquare N}(hQ:C.heavy μ M Q):
    2*Q.side≤1:=by
  have hμ:μ Q.cell≤1:=(measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hReal:=ENNReal.toReal_mono ENNReal.one_ne_top hμ
  rw [ENNReal.toReal_one] at hReal
  have hA:=mul_le_mul_of_nonneg_right hM Q.side_pos.le
  exact hA.trans (hQ.2.trans hReal)

/-- Actual positive normalized logarithmic capacity of the local
compact obstacle piece in a heavy candidate. The only analytic
hypothesis is finite energy of the actual physical current measure
(as will follow from equilibrium). -/
theorem heavy_normalized_capacity_pos
    (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))[IsProbabilityMeasure μ]
    (hSupp:μ C.actualObstacleᶜ=0)
    (hEnergy:jwLogEnergy (Measure.map (physicalPoint N) μ)≠∞)
    {M:ℝ}(hM:2≤M){Q:JWGridSquare N}(hQ:C.heavy μ M Q):
    0<jwLogCapacity (Q.normalizedCompact C.actualObstacle):=by
  let ν:=Measure.map (physicalPoint N) μ
  haveI:IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff
    (physicalPoint_continuous N).measurable.aemeasurable).mpr inferInstance
  have hMpos:0<M:=by linarith
  have hMass:=C.heavy_physical_piece_mass_pos μ hSupp hMpos hQ
  let K:=C.actualObstacle∩Q.closedSquare 0
  have hK:IsCompact K:=C.actualObstacle_compact.inter_right
    (Q.closedSquare_isCompact 0).isClosed
  have hNe:K.Nonempty:=by
    by_contra H
    have he:K=∅:=Set.not_nonempty_iff_eq_empty.mp H
    change 0<ν (physicalPoint N '' K) at hMass
    rw [he,image_empty,measure_empty] at hMass
    exact (lt_irrefl _ hMass)
  have hPhysCompact:IsCompact (Q.physicalCompact C.actualObstacle):=
    hK.image (physicalPoint_continuous N)
  have hCap:0<jwLogCapacity (Q.physicalCompact C.actualObstacle):=by
    by_contra H
    have hz:jwLogCapacity (Q.physicalCompact C.actualObstacle)=0:=
      le_antisymm (le_of_not_gt H) (jwLogCapacity_nonneg' _)
    exact (ne_of_gt hMass)
      (jw_finite_energy_capacity_null ν hEnergy hPhysCompact.measurableSet hz)
  rw [physicalCompact_capacity_scale Q C.actualObstacle_compact hNe
    (C.heavy_side_le_half μ hM hQ)] at hCap
  have ha : 0≤2*Q.side := (mul_pos (by norm_num) Q.side_pos).le
  exact pos_of_mul_pos_right hCap ha

/-- Concrete capacity-based positive replacement radius for every
admissible heavy square, sufficient to discharge the local-radius
premise of actual_finite_stopping. -/
theorem heavy_capacityRadius_valid
    (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))[IsProbabilityMeasure μ]
    (hSupp:μ C.actualObstacleᶜ=0)
    (hEnergy:jwLogEnergy (Measure.map (physicalPoint N) μ)≠∞)
    {M:ℝ}(hM:2≤M){Q:JWGridSquare N}(hQ:C.heavy μ M Q)
    {s:ℝ}(hs:0≤s):
    0<Q.capacityRadius C.actualObstacle s∧
      Q.capacityRadius C.actualObstacle s<(Q.unitSide:ℝ)/2:=
  Q.capacityRadius_pos_small _ hs (C.heavy_normalized_capacity_pos μ hSupp hEnergy hM hQ)

end JWStoppingState
#print axioms JWGridSquare.physicalPoint_injective
#print axioms JWStoppingState.heavy_compact_piece_mass_pos
#print axioms JWStoppingState.heavy_physical_piece_mass_pos
#print axioms JWStoppingState.heavy_normalized_capacity_pos
#print axioms JWStoppingState.heavy_capacityRadius_valid
end Caloric.Actual
