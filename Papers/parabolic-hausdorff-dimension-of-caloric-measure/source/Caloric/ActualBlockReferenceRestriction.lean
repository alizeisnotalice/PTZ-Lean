import Caloric.ActualBlockWindowRestriction

/-! True reference-law restrictions to the compact seven-unit
block, for independent entrance at the lower/upper face.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1200000

theorem actualBlockReference_forward_restrict {D:Set (SpaceTime 1)}(hD:IsClosed D)
    (C:Set (Spatial 1))(b:ℝ):
    actualReferenceHit (hD.inter (actualTimeBand_closed 0 b)).isOpen_compl C=
      (actualReferenceHit hD.isOpen_compl C).restrict (actualTimeBand 0 b):=by
  let R:=D∩actualTimeBand (n:=1) 0 b
  have hR:IsClosed R:=hD.inter (actualTimeBand_closed 0 b)
  let η:Measure (Spatial 1):=(volume:Measure (Spatial 1)).withDensity (allPoleEntranceWeight C)
  let f(x:Spatial 1):SpaceTime 1:=(x,timeMake 0)
  have hf:Measurable f:=measurable_id.prodMk measurable_const
  apply Measure.ext
  intro E hE
  unfold actualReferenceHit allPoleEntranceLaw
  rw [Measure.restrict_apply hE,Measure.bind_apply hE (Kernel.measurable _).aemeasurable,
    Measure.bind_apply (hE.inter (actualTimeBand_closed 0 b).measurableSet) (Kernel.measurable _).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hE) hf,
    lintegral_map (Kernel.measurable_coe _ (hE.inter (actualTimeBand_closed 0 b).measurableSet)) hf]
  apply lintegral_congr
  intro x
  rw [actualPhysicalHitKernel_caloric,actualPhysicalHitKernel_caloric,
    actualBlockWindow_caloric_restrict (wienerMeasure 1) .forward hD 0 b (f x) rfl,
    Measure.restrict_apply hE]

theorem actualBlockReference_backward_restrict {D:Set (SpaceTime 1)}(hD:IsClosed D)
    (C:Set (Spatial 1))(b:ℝ):
    actualBlockBackwardReference (hD.inter (actualTimeBand_closed 0 b)).isOpen_compl C b=
      (actualBlockBackwardReference hD.isOpen_compl C b).restrict (actualTimeBand 0 b):=by
  let R:=D∩actualTimeBand (n:=1) 0 b
  have hR:IsClosed R:=hD.inter (actualTimeBand_closed 0 b)
  let η:Measure (Spatial 1):=(volume:Measure (Spatial 1)).withDensity (allPoleEntranceWeight C)
  let f(x:Spatial 1):SpaceTime 1:=(x,timeMake b)
  have hf:Measurable f:=measurable_id.prodMk measurable_const
  apply Measure.ext
  intro E hE
  unfold actualBlockBackwardReference
  rw [actualBlockBackwardReference_entrance,Measure.restrict_apply hE,
    Measure.bind_apply hE (Kernel.measurable _).aemeasurable,
    Measure.bind_apply (hE.inter (actualTimeBand_closed 0 b).measurableSet) (Kernel.measurable _).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hE) hf,
    lintegral_map (Kernel.measurable_coe _ (hE.inter (actualTimeBand_closed 0 b).measurableSet)) hf]
  apply lintegral_congr
  intro x
  rw [actualBackwardHitKernel_caloric,actualBackwardHitKernel_caloric,
    actualBlockWindow_caloric_restrict (wienerMeasure 1) .backward hD 0 b (f x) rfl,
    Measure.restrict_apply hE]

/-- Restricting an exhausted reference measure and each retained
piece preserves both exhaustion and every original ball bound. -/
theorem actualBlockRestriction_exhaustion (ν:Measure (SpaceTime 1))(σ:ℕ→Measure (SpaceTime 1))
    (hExh:∀E:Set (SpaceTime 1),MeasurableSet E→(⨆N,σ N E)=ν E)
    (a b:ℝ):
    ∀E:Set (SpaceTime 1),MeasurableSet E→
      (⨆N,((σ N).restrict (actualTimeBand a b)) E)=(ν.restrict (actualTimeBand a b)) E:=by
  intro E hE
  simp_rw [Measure.restrict_apply hE]
  exact hExh _ (hE.inter (actualTimeBand_closed _ _).measurableSet)

end Caloric.Actual
