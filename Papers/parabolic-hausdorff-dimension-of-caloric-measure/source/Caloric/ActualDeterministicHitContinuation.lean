import Caloric.ActualRenewalNestedMarkov
import Caloric.ActualKilledComposition

/-! True first-hit law after a deterministic strict survival
time. The physical clock is retained exactly, and infinite
exits are discarded (subprobability, not conditioned mass).
This is independent of any later caloric measure dimension
argument. Source-only until checked. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1600000

def actualAdvanceTime {n:ℕ}(z:SpaceTime n)(u:ℝ≥0)(x:Spatial n):SpaceTime n:=
  (x,timeMake (clockTime .forward (timeValue z.2) u))

theorem actualAdvanceTime_measurable {n:ℕ}(z:SpaceTime n)(u:ℝ≥0):
    Measurable (actualAdvanceTime z u):=measurable_id.prodMk measurable_const

def actualDelayedHitLaw {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(u:ℝ≥0):Measure (SpaceTime n):=
  Measure.map (fun p=>actualPhysicalExitRecord Ω (z,p))
    ((wienerMeasure n).restrict {p|(u:ℝ≥0∞)<exitTime .forward Ω z p∧exitTime .forward Ω z p≠⊤})

theorem actualDelayedHitLaw_le {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(z:SpaceTime n)(u:ℝ≥0):
    actualDelayedHitLaw Ω z u≤actualPhysicalHitKernel hΩ z:=by
  rw [actualPhysicalHitKernel_measure hΩ z]
  unfold actualDelayedHitLaw
  have hSub:{p:SpatialPath n|(u:ℝ≥0∞)<exitTime .forward Ω z p∧exitTime .forward Ω z p≠⊤}⊆
      finiteExitSet .forward Ω z:=fun p hp=>hp.2
  exact Measure.map_mono (Measure.restrict_mono hSub le_rfl)
    ((actualPhysicalExitRecord_measurable hΩ).comp (measurable_const.prodMk measurable_id))

/-- Actual deterministic continuation Markov law, including
true time/location under the survival-conditioned past. -/
theorem actualDelayedHit_frame {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hOn:Ωᶜ.Nonempty)
    (z:SpaceTime n)(u:ℝ≥0):
    Measure.map (fun p:SpatialPath n=>(trajectory .forward z p u,spatialPathShift u p))
      ((wienerMeasure n).restrict {p|(u:ℝ≥0∞)<exitTime .forward Ω z p})=
      (Measure.map (actualAdvanceTime z u) (killedPositionLaw .forward Ω (z,u))).prod (wienerMeasure n):=by
  let P:=wienerMeasure n
  let S:Set (SpatialPath n):={p|(u:ℝ≥0∞)<exitTime .forward Ω z p}
  let R:=P.restrict S
  let V(p:SpatialPath n):=actualState z.1 p u
  let U(p:SpatialPath n):=actualFrame z.1 p u
  have hS:S=coordPast u ⁻¹' (pastHitEvent .forward Ω z u)ᶜ:=strictSurvival_past_set .forward hΩ hOn z u
  have hLaw:Measure.map U R=(Measure.map V R).prod P:=by
    unfold R
    rw [hS]
    exact deterministic_full_frame_law (wienerLaw_actual n) z.1 u
      (pastHitEvent_measurable .forward Ω z u).compl
  let f:StopState n→SpaceTime n:=actualAdvanceTime z u∘Prod.snd
  let Q:StopFrame n→SpaceTime n×SpatialPath n:=Prod.map f id
  have hf:Measurable f:=(actualAdvanceTime_measurable z u).comp measurable_snd
  have hQ:Measurable Q:=hf.prodMap measurable_id
  have hV:Measurable V:=(actualState_joint_continuous z.1).measurable.comp (measurable_id.prodMk measurable_const)
  have hU:Measurable U:=(actualFrame_joint_continuous z.1).measurable.comp (measurable_id.prodMk measurable_const)
  have hPos:Measurable (fun p:SpatialPath n=>physicalPos z.1 u p):=
    physicalPos_variable_measurable z.1 measurable_const
  have hMap:(Measure.map (f∘V) R)=Measure.map (actualAdvanceTime z u) (killedPositionLaw .forward Ω (z,u)):=by
    unfold killedPositionLaw
    change _=Measure.map (actualAdvanceTime z u) (Measure.map (fun p=>physicalPos z.1 u p) R)
    rw [Measure.map_map (actualAdvanceTime_measurable z u) hPos]
    rfl
  change Measure.map (Q∘U) R=_
  rw [←Measure.map_map hQ hU,hLaw,←Measure.map_prod_map _ _ hf measurable_id,
    Measure.map_id,Measure.map_map hf hV,hMap]

theorem actualDelayedHit_restart {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (z:SpaceTime n)(u:ℝ≥0)(p:SpatialPath n)(hu:(u:ℝ≥0∞)<exitTime .forward Ω z p):
    let v:PhysicalExitInput n:=(trajectory .forward z p u,spatialPathShift u p)
    (exitTime .forward Ω z p≠⊤↔v∈actualPhysicalExitSuccess Ω)∧
      (exitTime .forward Ω z p≠⊤→actualPhysicalExitRecord Ω (z,p)=actualPhysicalExitRecord Ω v):=by
  intro v
  have he:exitTime .forward Ω z p=(u:ℝ≥0∞)+exitTime .forward Ω v.1 v.2:=
    exitTime_restart_eq hΩ z p u hu.le
  have hEq:(exitTime .forward Ω z p≠⊤)↔exitTime .forward Ω v.1 v.2≠⊤:=by
    rw [he,ENNReal.add_ne_top]
    exact and_iff_right ENNReal.coe_ne_top
  refine ⟨hEq,?_⟩
  intro hFin
  have hR:=hEq.mp hFin
  have hNN:(exitTime .forward Ω z p).toNNReal=u+(exitTime .forward Ω v.1 v.2).toNNReal:=by
    rw [he,ENNReal.toNNReal_add ENNReal.coe_ne_top hR,ENNReal.toNNReal_coe]
  unfold actualPhysicalExitRecord
  rw [hNN,actual_trajectory_restart]

theorem actualDelayedHit_bind {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hOn:Ωᶜ.Nonempty)
    (z:SpaceTime n)(u:ℝ≥0):
    actualDelayedHitLaw Ω z u=
      (Measure.map (actualAdvanceTime z u) (killedPositionLaw .forward Ω (z,u))).bind
        (actualPhysicalHitKernel hΩ):=by
  let P:=wienerMeasure n
  let S:Set (SpatialPath n):={p|(u:ℝ≥0∞)<exitTime .forward Ω z p}
  let R:=P.restrict S
  let F(p:SpatialPath n):=(trajectory .forward z p u,spatialPathShift u p)
  let E:=actualPhysicalExitSuccess Ω
  have hF:Measurable F:=
    ((continuous_trajectory_joint .forward z).measurable.comp (measurable_id.prodMk measurable_const)).prodMk
      (spatialPathShift_measurable u)
  have hE:=actualPhysicalExitSuccess_measurable hΩ
  have hS:MeasurableSet S:=measurableSet_lt measurable_const (exitTime_measurable hΩ z)
  have hLaw:Measure.map F R=(Measure.map (actualAdvanceTime z u) (killedPositionLaw .forward Ω (z,u))).prod P:=
    actualDelayedHit_frame hΩ hOn z u
  have hRestr:R.restrict (F ⁻¹' E)=
      P.restrict {p|(u:ℝ≥0∞)<exitTime .forward Ω z p∧exitTime .forward Ω z p≠⊤}:=by
    unfold R
    rw [Measure.restrict_restrict (hF hE)]
    congr 1
    ext p
    constructor
    · rintro ⟨hE',hSurv⟩
      exact ⟨hSurv,(actualDelayedHit_restart hΩ z u p hSurv).1.mpr hE'⟩
    · rintro ⟨hSurv,hFin⟩
      exact ⟨(actualDelayedHit_restart hΩ z u p hSurv).1.mp hFin,hSurv⟩
  have hFin:MeasurableSet {p:SpatialPath n|(u:ℝ≥0∞)<exitTime .forward Ω z p∧exitTime .forward Ω z p≠⊤}:=
    hS.inter (finiteExitSet_measurable hΩ z)
  symm
  calc
    _=Measure.map (actualPhysicalExitRecord Ω)
        (((Measure.map (actualAdvanceTime z u) (killedPositionLaw .forward Ω (z,u))).prod P).restrict E):=
      actualPhysicalHitKernel_bind_map hΩ _
    _=Measure.map (actualPhysicalExitRecord Ω∘F) (R.restrict (F ⁻¹' E)):=by
      rw [←hLaw,Measure.restrict_map hF hE,Measure.map_map (actualPhysicalExitRecord_measurable hΩ) hF]
    _=_:=by
      rw [hRestr]
      unfold actualDelayedHitLaw
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem hFin] with p hp
      exact ((actualDelayedHit_restart hΩ z u p hp.1).2 hp.2).symm

theorem actualDelayedHit_apply {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (z:SpaceTime n)(u:ℝ≥0){E:Set (SpaceTime n)}(hE:MeasurableSet E):
    actualDelayedHitLaw Ω z u E=(wienerMeasure n)
      {p|(u:ℝ≥0∞)<exitTime .forward Ω z p∧exitTime .forward Ω z p≠⊤∧
        actualPhysicalExitRecord Ω (z,p)∈E}:=by
  have hR:Measurable (fun p:SpatialPath n=>actualPhysicalExitRecord Ω (z,p)):=
    (actualPhysicalExitRecord_measurable hΩ).comp (measurable_const.prodMk measurable_id)
  unfold actualDelayedHitLaw
  rw [Measure.map_apply hR hE,Measure.restrict_apply (hR hE)]
  congr 1
  ext p
  change actualPhysicalExitRecord Ω (z,p)∈E∧((u:ℝ≥0∞)<exitTime .forward Ω z p∧exitTime .forward Ω z p≠⊤)↔
    (u:ℝ≥0∞)<exitTime .forward Ω z p∧exitTime .forward Ω z p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈E
  tauto

theorem actualDelayedHit_eval {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hOn:Ωᶜ.Nonempty)
    (z:SpaceTime n)(u:ℝ≥0){E:Set (SpaceTime n)}(hE:MeasurableSet E):
    actualDelayedHitLaw Ω z u E=
      ∫⁻x,actualPhysicalHitKernel hΩ (actualAdvanceTime z u x) E∂killedPositionLaw .forward Ω (z,u):=by
  rw [actualDelayedHit_bind hΩ hOn z u,Measure.bind_apply hE (Kernel.measurable _).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hE) (actualAdvanceTime_measurable z u)]

end Caloric.Actual
