import Caloric.ActualJWPaddedGridData
import Caloric.ActualJWStateObstacle
import Caloric.ActualJWStoppingMass

/-! The actual stopped finite disk configuration lies in a fixed
small physical disk, uniformly in its number of cells. Each surviving
cell contains an original fine cell, and its own side is controlled
by actual probability/heavy mass. This is the physical enclosure
needed to apply the normalized Green/entropy theorem. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex
open JWGridSquare
set_option maxHeartbeats 1400000

theorem jwGridShift_norm_le (N:ℕ):‖jwGridShift N‖≤jwMesh N:=by
  unfold jwGridShift
  rw [jwPhysicalPoint_complex_formula,jwMesh_physicalMesh,anchor_center,anchor_center]
  have hρ:0≤physicalMesh N:=(physicalMesh_pos N).le
  calc
    _≤|(((physicalMesh N*(1/2):ℝ):ℂ)+((physicalMesh N*(1/2):ℝ):ℂ)*I).re|+
      |(((physicalMesh N*(1/2):ℝ):ℂ)+((physicalMesh N*(1/2):ℝ):ℂ)*I).im|:=
        Complex.norm_le_abs_re_add_abs_im _
    _=physicalMesh N:=by simp [abs_of_nonneg hρ];ring

theorem jwGridComplex_in_closedSquare {N:ℕ}(Q:JWGridSquare N)
    {x:Fin 2→ℝ}(hx:x∈Q.closedSquare 0):
    dist (gridComplexHomeomorph N x) (gridComplexHomeomorph N Q.center)<Q.side:=by
  rw [gridComplexHomeomorph_apply,gridComplexHomeomorph_apply,
    diskCoordinate.isometry.dist_eq]
  exact closed_square_physical_inside Q hx

theorem jw_stopped_side_le {N k:ℕ}{O A:Finset (JWGridSquare N)}
    (C:JWStoppingState N k O A)
    (μ:Measure (Fin 2→ℝ))[IsProbabilityMeasure μ]
    {M c:ℝ}(hM:0<M)(hc:0<c)
    (hFine:∀P∈O,P.level.val=N)
    (hHeavy:∀P∈C.retainedHeavy,c*M*P.side≤(μ P.cell).toReal):
    ∀P∈C.active,P.side≤max (jwMesh N) (1/(c*M)):=by
  intro P hp
  by_cases hh:P∈C.history
  · have h:=hHeavy P (Finset.mem_filter.mpr ⟨hp,hh⟩)
    have hμ:μ P.cell≤1:=(measure_mono (subset_univ _)).trans_eq measure_univ
    have hν:=ENNReal.toReal_mono ENNReal.one_ne_top hμ
    rw [ENNReal.toReal_one] at hν
    have hS:P.side≤1/(c*M):=(le_div_iff₀ (mul_pos hc hM)).2 (by nlinarith)
    exact hS.trans (le_max_right _ _)
  · have hO: P∈O:=(C.origin P hp).resolve_right hh
    have hU: P.unitSide=1:=side_of_level_max P (hFine P hO)
    unfold side
    rw [hU,Int.cast_one,one_mul,←jwMesh_physicalMesh]
    exact le_max_left _ _

theorem jw_stopped_side_le_from_sum {N k:ℕ}{O A:Finset (JWGridSquare N)}
    (C:JWStoppingState N k O A){M:ℝ}(hM:0<M)
    (hFine:∀P∈O,P.level.val=N)
    (hHeavy:(∑P∈C.retainedHeavy,P.side)≤16/M):
    ∀P∈C.active,P.side≤max (jwMesh N) (16/M):=by
  intro P hp
  by_cases hh:P∈C.history
  · have hP:P∈C.retainedHeavy:=Finset.mem_filter.mpr ⟨hp,hh⟩
    exact ((Finset.single_le_sum (fun Q _=>Q.side_pos.le) hP).trans hHeavy).trans
      (le_max_right _ _)
  · have hO:P∈O:=(C.origin P hp).resolve_right hh
    unfold side
    rw [side_of_level_max P (hFine P hO),Int.cast_one,one_mul,←jwMesh_physicalMesh]
    exact le_max_left _ _

theorem jw_stopped_obstacle_enclosed {N k:ℕ}{O A:Finset (JWGridSquare N)}
    (C:JWStoppingState N k O A)
    (K:JWGridSquare N→Set (Fin 2→ℝ))
    (hFine:∀P∈O,P.level.val=N)
    (hNe:∀P∈O,(K P).Nonempty)(hCell:∀P∈O,K P⊆P.closedSquare 0)
    (hSmall:∀P∈O,jwGridCentered N '' K P⊆closedBall (0:ℂ) (1/4))
    (hMesh:jwMesh N≤1/32)(hSize:∀P∈C.active,P.side≤1/16):
    gridComplexHomeomorph N '' C.actualObstacle⊆ball (0:ℂ) (1/2):=by
  rintro z ⟨x,hx,rfl⟩
  unfold JWStoppingState.actualObstacle obstacle at hx
  obtain ⟨P,hP⟩:=mem_iUnion.mp hx
  obtain ⟨hp,hxP⟩:=mem_iUnion.mp hP
  obtain ⟨I,hi,hIP⟩:=C.contains_original P hp
  obtain ⟨y,hy⟩:=hNe I hi
  have hY:‖jwGridCentered N y‖≤1/4:=by
    simpa [mem_closedBall,dist_zero_right] using hSmall I hi (mem_image_of_mem _ hy)
  have hn:‖gridComplexHomeomorph N y‖≤1/4+jwMesh N:=by
    rw [jwGridComplexHomeomorph_uncenter]
    exact (norm_add_le _ _).trans (add_le_add hY (jwGridShift_norm_le N))
  have hSI:I.side=jwMesh N:=by
    unfold side
    rw [side_of_level_max I (hFine I hi),Int.cast_one,one_mul,←jwMesh_physicalMesh]
  have hDistI:=jwGridComplex_in_closedSquare I (hCell I hi hy)
  have hIC:I.center∈I.cell:=by
    intro j
    have hs:0<(I.unitSide:ℝ):=by exact_mod_cast I.unitSide_pos
    simp [JWGridSquare.center,cell,expanded]
    push_cast
    constructor <;> nlinarith
  have hDistP:=jwGridComplex_in_closedSquare P (cell_subset_closedSquare P (hIP hIC))
  have hDistX:=jwGridComplex_in_closedSquare P
    (cell_subset_closedSquare P (actualDisk_subset_cell (C.small_radius P hp) hxP))
  rw [mem_ball,dist_zero_right]
  calc
    ‖gridComplexHomeomorph N x‖=
      dist (gridComplexHomeomorph N x) (0:ℂ):=(dist_zero_right _).symm
    _≤dist (gridComplexHomeomorph N x) (gridComplexHomeomorph N P.center)+
        dist (gridComplexHomeomorph N P.center) (0:ℂ):=dist_triangle _ _ _
    _≤dist (gridComplexHomeomorph N x) (gridComplexHomeomorph N P.center)+
        (dist (gridComplexHomeomorph N P.center) (gridComplexHomeomorph N I.center)+
          dist (gridComplexHomeomorph N I.center) (0:ℂ)):=by
            gcongr;exact dist_triangle _ _ _
    _≤dist (gridComplexHomeomorph N x) (gridComplexHomeomorph N P.center)+
        (dist (gridComplexHomeomorph N P.center) (gridComplexHomeomorph N I.center)+
          (dist (gridComplexHomeomorph N I.center) (gridComplexHomeomorph N y)+
            dist (gridComplexHomeomorph N y) (0:ℂ))):=by
              gcongr;exact dist_triangle _ _ _
    _<1/2:=by
      rw [dist_comm (gridComplexHomeomorph N P.center) (gridComplexHomeomorph N I.center),
        dist_comm (gridComplexHomeomorph N I.center) (gridComplexHomeomorph N y),dist_zero_right]
      linarith [hDistI,hDistP,hDistX,hSize P hp,hMesh,hn,hSI]

end Caloric.Actual
