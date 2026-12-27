import Caloric.ActualInteriorExceptional
import Caloric.ActualSourceSpatialImmediate
import Caloric.ActualEssentialBoundary
import Caloric.ActualHeatPolarAC

/-! Actual stochastic boundary regularity of the literal source
bounded central component. The exceptional set is quantitatively
smaller than the spatial dimension, and the actual heat exit law
ignores it. The exact analytic PWB identification is a separate
scope obligation; this statement does not supply it as a premise. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Function
set_option maxHeartbeats 1800000

theorem actual_source_boundary_immediate {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤u i k-u i j)
    (n:ℕ)(c:Clock)(z:SpaceTime (n+1))
    (hz:z∈frontier (sourceBoundedDomain (sourceLiteralBlock M u)))
    (hBad:z∉sourceInteriorExceptional M n u):
    wienerMeasure (n+1) (actualImmediateReturn c
      (sourceBoundedDomain (sourceLiteralBlock M u)) z)=1:=by
  let D:=sourceLiteralBlock M u
  have hGeom:=sourceLiteralBlock_geometry hM u
  have hD:IsCompact D:=hGeom.1
  have hT:∀w∈D,0≤timeValue w.2∧timeValue w.2≤7:=hGeom.2.2
  have hX:=sourceLiteralBlock_unit_bound hM u
  have hB:∀y:SpaceTime 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward (actualPeriodicObstacle D)ᶜ y p≤14}:=
    actualSourcePeriodic_fourteen (sourceListK_ge16 hM) (sourceListRho_bounds hM).1.le
      ((sourceListRho_bounds hM).2.1.trans (by norm_num)) u hSep .forward
  have hCover:=sourceBoundedDomain_frontier_cover hD hX hT
    (C:=Icc (-1/4:ℝ) 0) Subset.rfl hGeom.2.1 hz
  rcases hCover with hFace|hIn
  · exact actual_source_outer_face_immediate hD hX hT hB c z hFace
  · rcases hIn with hActive|hSeam
    · obtain ⟨I,hI,hStrip⟩:=mem_iUnion.mp hActive
      have hGood:z∉sourceFullStripObstacle (sourceBaseBadPlane M u) I:=by
        intro h
        exact hBad (Or.inl (mem_iUnion.2 ⟨I,h⟩))
      have hReg:=actual_scaled_periodic_immediate_outside
        (sourceStripAxis I) (pow_pos (sourceStripLength_pos I) 2) (sourceStripShift I)
        hD hX hT (actual_source_base_bad_compl_immediate hM u hSep) c z hI hGood
      apply actual_immediate_local_transfer c (sourceBoundedDomain_open hD hX hT)
        (sourceFullStripObstacle_closed hD hX hT I).isOpen_compl
        (sourceStripOpen_open I)
        (show ((sourceFullStripObstacle D I)ᶜ)ᶜ.Nonempty by rw [compl_compl];exact ⟨z,hI⟩)
        (show (sourceBoundedDomain (n:=n) D)ᶜ.Nonempty from
          ⟨z,by exact ((sourceBoundedDomain_open hD hX hT).frontier_eq.symm ▸ hz).2⟩)
        z hStrip _ hReg
      intro y hy
      exact sourceBoundedDomain_active D I ⟨hy.1,sourceStripOpen_sub_closed I hy.2⟩
    · exact False.elim (hBad (Or.inr hSeam))

theorem actual_source_exceptional_dim_strict {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤u i k-u i j)(n:ℕ):
    dimH (sourceInteriorExceptional M n u)<((n+1:ℕ):ℝ≥0∞):=by
  apply (actual_source_interior_exceptional_dim hM u hSep n).trans_lt
  have he:((n+1:ℕ):ℝ≥0∞)=ENNReal.ofReal ((n:ℝ)+1):=by
    calc
      _=ENNReal.ofReal ((n+1:ℕ):ℝ):=(ENNReal.ofReal_natCast _).symm
      _=_:=by push_cast; rfl
  rw [he]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
  have hMp:0<(M:ℝ):=by exact_mod_cast(show 0<M by omega)
  have hM19:(19:ℝ)≤M:=by exact_mod_cast hM
  have hFrac:2/(M:ℝ)<1:=(div_lt_one hMp).2 (by linarith)
  linarith

theorem actual_source_exceptional_caloric_null {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤u i k-u i j)
    (n:ℕ)(c:Clock){z:SpaceTime (n+1)}
    (hz:z∈sourceBoundedDomain (sourceLiteralBlock M u)):
    caloricMeasure (wienerMeasure (n+1)) c
      (sourceBoundedDomain (sourceLiteralBlock M u)) z (sourceInteriorExceptional M n u)=0:=by
  let D:=sourceLiteralBlock M u
  let Ω:=sourceBoundedDomain (n:=n) D
  have hG:=sourceLiteralBlock_geometry hM u
  have hΩ:IsOpen Ω:=sourceBoundedDomain_open hG.1 (sourceLiteralBlock_unit_bound hM u) hG.2.2
  have hC:Ωᶜ.Nonempty:=by
    refine ⟨(0,timeMake 2),?_⟩
    intro h
    have hT:|timeValue (timeMake 2)|<1:=(sourceBoundedDomain_subset_box D h).2
    norm_num at hT
  have hH:μH[((n+1:ℕ):ℝ)] (sourceInteriorExceptional M n u)=0:=by
    exact hausdorffMeasure_of_dimH_lt (d:=(n+1:ℕ))
      (actual_source_exceptional_dim_strict hM u hSep n)
  exact (actual_caloric_AC_Hn (Nat.succ_pos n) (c:=c) hΩ hC hz) hH

theorem actual_source_boundary_test_limit {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)
    (hSep:∀i j k,j<k→26*anchorRad (2*sourceListK M) i≤u i k-u i j)
    (n:ℕ)(c:Clock)(z:SpaceTime (n+1))
    (hz:z∈frontier (sourceBoundedDomain (sourceLiteralBlock M u)))
    (hBad:z∉sourceInteriorExceptional M n u)
    (zj:ℕ→SpaceTime (n+1))(hInside:∀j,zj j∈sourceBoundedDomain (sourceLiteralBlock M u))
    (hConv:Tendsto zj atTop (𝓝 z))(φ:SpaceTime (n+1)→ᵇℝ):
    Tendsto (fun j=>∫w,φ w∂caloricMeasure (wienerMeasure (n+1)) c
      (sourceBoundedDomain (sourceLiteralBlock M u)) (zj j)) atTop (𝓝 (φ z)):=by
  let D:=sourceLiteralBlock M u
  let Ω:=sourceBoundedDomain (n:=n) D
  have hG:=sourceLiteralBlock_geometry hM u
  have hΩ:IsOpen Ω:=sourceBoundedDomain_open hG.1 (sourceLiteralBlock_unit_bound hM u) hG.2.2
  exact actual_regular_boundary_test hΩ
    ⟨z,(hΩ.frontier_eq.symm ▸ hz).2⟩ (by norm_num :(-1:ℝ)<1)
    (fun w hw=>abs_lt.mp (sourceBoundedDomain_subset_box D hw).2)
    z (actual_source_boundary_immediate hM u hSep n c z hz hBad) zj hInside hConv φ

end Caloric.Actual
