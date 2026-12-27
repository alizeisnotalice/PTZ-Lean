import Caloric.ActualInteriorExceptional

/-! Borel structure of the actual exceptional family. Hausdorff
dimension and nullity need not assume measurability, but this also
identifies a literal countable Borel exceptional support. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Function
set_option maxHeartbeats 1200000

theorem actual_onsetBad_measurable (v:ℕ→ℤ→ℝ)(h:ℕ→ℝ)(m:ℕ):
    MeasurableSet {t|onsetBad v h m t}:=by
  have he:{t|onsetBad v h m t}=
      ⋃i:Fin m,⋃j:ℤ,Icc (v i j-h m) (v i j):=by
    ext t
    simp only [mem_setOf_eq,onsetBad,mem_iUnion,mem_Icc]
    constructor
    · rintro ⟨i,hi,j,hL,hR⟩
      exact ⟨⟨i,hi⟩,j,by linarith,by linarith⟩
    · rintro ⟨i,j,hL,hR⟩
      exact ⟨i,i.2,j,by linarith,by linarith⟩
  rw [he]
  exact MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun j=>measurableSet_Icc

theorem actual_allBadTimes_measurable (v:ℕ→ℤ→ℝ)(h:ℕ→ℝ)(L U:ℝ)(m0:ℕ):
    MeasurableSet (allBadTimes v h L U m0):=by
  have he:allBadTimes v h L U m0=Icc L U∩
      ⋂m:ℕ,{t|onsetBad v h (m0+m) t}:=by
    ext t
    simp only [allBadTimes,mem_setOf_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨ht,h⟩;exact ⟨ht,fun m=>h _ (Nat.le_add_right _ _)⟩
    · rintro ⟨ht,h⟩
      refine ⟨ht,?_⟩
      intro m hm
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
      exact h k
  rw [he]
  exact measurableSet_Icc.inter (MeasurableSet.iInter fun m=>actual_onsetBad_measurable _ _ _)

theorem actual_sourceBadCarrier_measurable {M:ℕ}(hM:19≤M)(v:ℕ→ℤ→ℝ)(L U:ℝ)(m0:ℕ):
    MeasurableSet (sourceBadCarrier M v L U m0):=by
  have hρ:0<contractRho M:=(sourceListRho_bounds hM).1
  have hρ1:contractRho M<1:=(sourceListRho_bounds hM).2.1.trans_lt (by norm_num)
  unfold sourceBadCarrier
  have he:timeMake '' allBadTimes v (sourceGoodHorizon M) L U m0=
      timeValue ⁻¹' allBadTimes v (sourceGoodHorizon M) L U m0:=by
    ext t
    constructor
    · rintro ⟨r,hr,rfl⟩;simpa using hr
    · intro ht;exact ⟨timeValue t,ht,timeMake_value t⟩
  rw [he]
  exact (renewalPhysicalCantor_compact hρ.le hρ1).measurableSet.prod
    (continuous_timeValue.measurable (actual_allBadTimes_measurable _ _ _ _ _))

theorem actual_sourceBaseBadPlane_measurable {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ):
    MeasurableSet (sourceBaseBadPlane M u):=by
  have hρ:0<contractRho M:=(sourceListRho_bounds hM).1
  have hρ1:contractRho M<1:=(sourceListRho_bounds hM).2.1.trans_lt (by norm_num)
  have hC:MeasurableSet (renewalPhysicalCantor (contractRho M)):=
    (renewalPhysicalCantor_compact hρ.le hρ1).measurableSet
  unfold sourceBaseBadPlane
  have he:∀E:Set (SpaceTime 1),timeReflect '' E=timeReflect ⁻¹' E:=by
    intro E
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩;change timeReflect (timeReflect y)∈E; rwa [timeReflect_involutive]
    · intro hx;exact ⟨timeReflect x,hx,timeReflect_involutive x⟩
  rw [he]
  exact ((MeasurableSet.iUnion fun m=>actual_sourceBadCarrier_measurable hM u 0 7 m).union
    (timeReflect_isometry.continuous.measurable
      (MeasurableSet.iUnion fun m=>actual_sourceBadCarrier_measurable hM _ (-7) 0 m))).union
    ((hC.prod (measurableSet_singleton _)).union (hC.prod (measurableSet_singleton _)))

theorem actual_periodicObstacle_measurable {D:Set (SpaceTime 1)}(hD:MeasurableSet D):
    MeasurableSet (actualPeriodicObstacle D):=by
  unfold actualPeriodicObstacle actualPeriodicCopy actualPeriodicTranslation
  apply MeasurableSet.iUnion
  intro i
  rw [actualBlockTranslate_image]
  apply (actualBlockTranslate_continuous _ _).measurable
  cases h:i.2.2
  · simpa [actualPeriodicBase,h] using hD
  · have hE:MeasurableSet (actualBlockReflect 15 '' D):=by
      rw [actualBlockReflect_image]
      exact (actualBlockReflect_continuous 15).measurable hD
    simpa [actualPeriodicBase,h] using hE

theorem actual_scaledPeriodic_measurable {n:ℕ}(i:Fin (n+1))(d:ℝ≥0)(a:ℝ)
    {D:Set (SpaceTime 1)}(hD:MeasurableSet D):
    MeasurableSet (actualSourceScaledPeriodic i d a D):=
  (actualBlockTranslate_continuous _ _).measurable
    ((actualParabolicNormalize_continuous d).measurable
      ((actualCoordinateProject_continuous i).measurable (actual_periodicObstacle_measurable hD)))

theorem actual_sourceInteriorExceptional_measurable {M:ℕ}(hM:19≤M)(u:ℕ→ℤ→ℝ)(n:ℕ):
    MeasurableSet (sourceInteriorExceptional M n u):=by
  unfold sourceInteriorExceptional
  have hG:=sourceLiteralBlock_geometry hM u
  exact (MeasurableSet.iUnion fun I:SourceStripIndex n=>actual_scaledPeriodic_measurable _ _ _
    (actual_sourceBaseBadPlane_measurable hM u)).union
    (MeasurableSet.iUnion fun J=>sourceTimeStripSeam_measurable hG.1
      (sourceLiteralBlock_unit_bound hM u) hG.2.2 J)

end Caloric.Actual
