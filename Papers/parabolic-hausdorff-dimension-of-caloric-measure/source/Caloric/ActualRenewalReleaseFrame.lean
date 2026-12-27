import Caloric.ActualRenewalReleaseKernel
import Caloric.ActualRenewalStaticFrame
import Caloric.ActualStateFutureBind

/-! Literal same-trajectory next-release state and whole future law.
The deterministic closure frame is the actual shifted Wiener path.
Conditional on the closure position, the static first contact of
C uses the proved actual first-exit frame, including immediate
contact. Retain only the genuine next-open-window event (measurable
from stopped state). Tonelli then yields actual subkernel × fresh
Wiener future, so iteration does not pretend that release events
are independent. Source-only until kernel check. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 750000

/-- Actual closure-to-static-contact time from its observed
placement (physical time irrelevant to spatial contact). -/
def renewalStaticTime (C:Set (Spatial 1))(v:Spatial 1×SpatialPath 1):ℝ≥0∞:=
  renewalCompactReturnTime C (v.1,timeMake 0) v.2

theorem renewalStaticTime_measurable {C:Set (Spatial 1)}(hC:IsClosed C):
    Measurable (renewalStaticTime C):=by
  let F:Spatial 1×SpatialPath 1→SpaceTime 1×SpatialPath 1:=fun v=>((v.1,timeMake 0),v.2)
  have hF:Measurable F:=(measurable_fst.prodMk measurable_const).prodMk measurable_snd
  change Measurable ((fun q:SpaceTime 1×SpatialPath 1=>renewalCompactReturnTime C q.1 q.2)∘F)
  exact (renewalCompactReturnTime_joint_measurable hC).comp hF

def renewalStaticNextState (C:Set (Spatial 1))(t:ℝ)(v:Spatial 1×SpatialPath 1):RenewalReleaseState:=
  (t+(renewalStaticTime C v).toReal,
    physicalPos v.1 (renewalStaticTime C v).toNNReal v.2)

theorem renewalStaticNextState_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(t:ℝ):
    Measurable (renewalStaticNextState C t):=by
  let τ:=renewalStaticTime C
  have hτ:=renewalStaticTime_measurable hC
  have hT:Measurable (fun v:Spatial 1×SpatialPath 1=>t+(τ v).toReal):=
    measurable_const.add (ENNReal.measurable_toReal.comp hτ)
  have hE:Measurable (fun v:Spatial 1×SpatialPath 1=>v.2 (τ v).toNNReal):=
    continuous_eval.measurable.comp (measurable_snd.prodMk (ENNReal.measurable_toNNReal.comp hτ))
  unfold renewalStaticNextState physicalPos
  exact hT.prodMk (measurable_fst.add (hE.const_smul (√(2:ℝ))))

def renewalStaticSelected (C:Set (Spatial 1))(w:RenewalPhase)(t:ℝ):Set (Spatial 1×SpatialPath 1):=
  {v|renewalStaticTime C v≠⊤∧renewalActualOpenAt (renewalStaticNextState C t v).1 w}

theorem renewalStaticSelected_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(t:ℝ):MeasurableSet (renewalStaticSelected C w t):=
  (measurableSet_eq_fun (renewalStaticTime_measurable hC) measurable_const).compl.inter
    (((renewalStaticNextState_measurable hC t).fst.prodMk measurable_const)
      renewalActualOpenAt_joint_measurable)

def renewalStaticFutureFrame (C:Set (Spatial 1))(t:ℝ)
    (v:Spatial 1×SpatialPath 1):RenewalReleaseState×SpatialPath 1:=
  (renewalStaticNextState C t v,spatialPathShift (renewalStaticTime C v).toNNReal v.2)

theorem renewalStaticFutureFrame_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(t:ℝ):
    Measurable (renewalStaticFutureFrame C t):=
  (renewalStaticNextState_measurable hC t).prodMk
    ((spatialPathShift_joint_continuous 1).measurable.comp
      ((ENNReal.measurable_toNNReal.comp (renewalStaticTime_measurable hC)).prodMk measurable_snd))

def renewalStaticSelectedKernel (C:Set (Spatial 1))(hC:IsClosed C)(w:RenewalPhase)(t:ℝ):
    Kernel (Spatial 1) RenewalReleaseState:=
  ((Kernel.id ×ₖ Kernel.const (Spatial 1) (wienerMeasure 1)).restrict
    (renewalStaticSelected_measurable hC w t)).map (renewalStaticNextState C t)

theorem renewalStaticSelectedKernel_apply {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(t:ℝ)(y:Spatial 1):
    renewalStaticSelectedKernel C hC w t y=
      Measure.map (fun p=>renewalStaticNextState C t (y,p))
        ((wienerMeasure 1).restrict (Prod.mk y ⁻¹' renewalStaticSelected C w t)):=by
  ext A hA
  have hF:Measurable (fun p=>renewalStaticNextState C t (y,p)):=
    (renewalStaticNextState_measurable hC t).comp (measurable_const.prodMk measurable_id)
  rw [renewalStaticSelectedKernel,Kernel.map_apply' _ (renewalStaticNextState_measurable hC t) _ hA,
    Kernel.restrict_apply' _ _ _ ((renewalStaticNextState_measurable hC t) hA),
    Kernel.id_prod_apply' _ _ (((renewalStaticNextState_measurable hC t) hA).inter
      (renewalStaticSelected_measurable hC w t)),Kernel.const_apply,
    Measure.map_apply hF hA,Measure.restrict_apply (hF hA)] <;> rfl

/-- Conditional at the actual closure position, the selected next
state and full continuous future have an actual product law. -/
theorem renewalStaticSelectedFrame_law {C:Set (Spatial 1)}(hC:IsClosed C)
    (hNE:C.Nonempty)(w:RenewalPhase)(t:ℝ)(y:Spatial 1):
    Measure.map (fun p=>renewalStaticFutureFrame C t (y,p))
      ((wienerMeasure 1).restrict (Prod.mk y ⁻¹' renewalStaticSelected C w t))=
      (renewalStaticSelectedKernel C hC w t y).prod (wienerMeasure 1):=by
  let P:=wienerMeasure 1
  let Ω:=renewalCompactReturnDomain C
  let z:SpaceTime 1:=(y,timeMake 0)
  let T:SpatialPath 1→ℝ≥0:=fun p=>(renewalStaticTime C (y,p)).toNNReal
  let V:SpatialPath 1→StopState 1:=fun p=>actualState y p (T p)
  let f:StopState 1→RenewalReleaseState:=fun s=>(t+(s.1:ℝ),s.2)
  let B:Set (StopState 1):={s|renewalActualOpenAt (t+(s.1:ℝ)) w}
  have hNE':Ωᶜ.Nonempty:=by
    obtain ⟨x,hx⟩:=hNE
    exact ⟨(x,timeMake 0),by simpa only [Ω,renewalCompactReturnDomain,mem_compl_iff,
      mem_setOf_eq,not_not] using hx⟩
  have hf:Measurable f:=(measurable_const.add (NNReal.continuous_coe.measurable.comp measurable_fst)).prodMk measurable_snd
  have hB:MeasurableSet B:=((measurable_const.add (NNReal.continuous_coe.measurable.comp
    measurable_fst)).prodMk measurable_const) renewalActualOpenAt_joint_measurable
  have hSel: (Prod.mk y ⁻¹' renewalStaticSelected C w t)=
      (finiteExitSet .forward Ω z)∩V ⁻¹' B:=by
    ext p
    change (renewalStaticTime C (y,p)≠⊤∧
      renewalActualOpenAt (t+(renewalStaticTime C (y,p)).toReal) w)↔
      (exitTime .forward Ω z p≠⊤∧renewalActualOpenAt (t+(T p:ℝ)) w)
    rfl
  have hNext:(fun p=>renewalStaticNextState C t (y,p))=f∘V:=rfl
  have hFrame:(fun p=>renewalStaticFutureFrame C t (y,p))=
      (fun p=>(f (V p),(actualFrame y p (T p)).2)):=rfl
  rw [renewalStaticSelectedKernel_apply hC w t y,hSel,hNext,hFrame]
  exact renewal_static_frame_selected (renewalCompactReturnDomain_open hC) hNE' z f hf hB

/-- Exact same-path future of a full release leg. The two shifts
are literal successive restrictions of the original continuous
trajectory, equivalently the shift by h+static return. -/
def renewalStateFuture (C:Set (Spatial 1))(w:RenewalPhase)(v:RenewalReleaseSample):SpatialPath 1:=
  spatialPathShift (renewalStateStaticReturn C w v).toNNReal (renewalStateShift w v)

theorem renewalStateFuture_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    Measurable (renewalStateFuture C w):=
  (spatialPathShift_joint_continuous 1).measurable.comp
    ((ENNReal.measurable_toNNReal.comp (renewalStateStaticReturn_measurable hC w)).prodMk
      (renewalStateShift_measurable w))

theorem renewalStateFuture_is_same_shift (C:Set (Spatial 1))(w:RenewalPhase)(v:RenewalReleaseSample):
    renewalStateFuture C w v=
      spatialPathShift (renewalStateResidual w v.1+(renewalStateStaticReturn C w v).toNNReal) v.2:=
  renewal_shift_add _ _ _

def renewalStateFutureFrame (C:Set (Spatial 1))(w:RenewalPhase)(v:RenewalReleaseSample):
    RenewalReleaseState×SpatialPath 1:=
  (renewalStateNext C w v,renewalStateFuture C w v)

theorem renewalStateFutureFrame_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    Measurable (renewalStateFutureFrame C w):=
  (renewalStateNext_measurable hC w).prodMk (renewalStateFuture_measurable hC w)

theorem renewalCompactReleaseKernel_as_map {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState):
    renewalCompactReleaseKernel C hC w s=
      Measure.map (fun p=>renewalStateNext C w (s,p))
        ((wienerMeasure 1).restrict (Prod.mk s ⁻¹' renewalStateContinue C w)):=by
  ext A hA
  have hF:Measurable (fun p=>renewalStateNext C w (s,p)):=
    (renewalStateNext_measurable hC w).comp (measurable_const.prodMk measurable_id)
  rw [renewalCompactReleaseKernel_apply hC w s hA,Measure.map_apply hF hA,
    Measure.restrict_apply (hF hA)]
  congr 1
  ext p
  exact and_comm

/-- Main actual release Markov law on the same initial path.
Condition after the deterministic actual closure by the true full
frame law, then integrate the genuine selected static first-exit
frame. The state marginal is exactly the explicit actual release
subkernel previously bounded by 1/7. -/
theorem renewalCompactReleaseFrame_law {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState):
    Measure.map (fun p=>renewalStateFutureFrame C w (s,p))
      ((wienerMeasure 1).restrict (Prod.mk s ⁻¹' renewalStateContinue C w))=
      (renewalCompactReleaseKernel C hC w s).prod (wienerMeasure 1):=by
  classical
  let P:=wienerMeasure 1
  let F:SpatialPath 1→RenewalReleaseState×SpatialPath 1:=fun p=>renewalStateFutureFrame C w (s,p)
  have hF:Measurable F:=(renewalStateFutureFrame_measurable hC w).comp
    (measurable_const.prodMk measurable_id)
  by_cases hs:s∈renewalReleaseLive C w
  · let h:=renewalStateResidual w s
    let G:SpatialPath 1→Spatial 1×SpatialPath 1:=fun p=>(physicalPos s.2 h p,spatialPathShift h p)
    let L:SpatialPath 1→Spatial 1:=fun p=>physicalPos s.2 h p
    let K:=renewalStaticSelectedKernel C hC w (s.1+(h:ℝ))
    let A:=renewalStaticSelected C w (s.1+(h:ℝ))
    let B:=renewalStaticFutureFrame C (s.1+(h:ℝ))
    have hNE:C.Nonempty:=⟨s.2,hs.1⟩
    have hL:Measurable L:=physicalPos_variable_measurable s.2 measurable_const
    have hG:Measurable G:=hL.prodMk
      ((spatialPathShift_joint_continuous 1).measurable.comp (measurable_const.prodMk measurable_id))
    have hA:MeasurableSet A:=renewalStaticSelected_measurable hC w _
    have hB:Measurable B:=renewalStaticFutureFrame_measurable hC _
    -- Actual closure frame law projected to position and full future.
    let Q:StopFrame 1→Spatial 1×SpatialPath 1:=Prod.map Prod.snd id
    have hQ:Measurable Q:=measurable_snd.prodMap measurable_id
    have hFrame:Measure.map (fun p=>actualFrame s.2 p h) P=
        (Measure.map (fun p=>actualState s.2 p h) P).prod P:=by
      have H:=deterministic_full_frame_law (wienerLaw_actual 1) s.2 h
        (A:=univ) MeasurableSet.univ
      simpa only [preimage_univ,Measure.restrict_univ] using H
    have hU:Measurable (fun p=>actualFrame s.2 p h):=
      (actualFrame_joint_continuous s.2).measurable.comp (measurable_id.prodMk measurable_const)
    have hV:Measurable (fun p=>actualState s.2 p h):=
      (actualState_joint_continuous s.2).measurable.comp (measurable_id.prodMk measurable_const)
    have hLaw:Measure.map G P=(Measure.map L P).prod P:=by
      have H:=congrArg (Measure.map Q) hFrame
      change Measure.map (Prod.map Prod.snd id) (Measure.map (fun p=>actualFrame s.2 p h) P)=
        Measure.map (Prod.map Prod.snd id) ((Measure.map (fun p=>actualState s.2 p h) P).prod P) at H
      rw [Measure.map_map hQ hU,←Measure.map_prod_map _ _ measurable_snd measurable_id,
        Measure.map_id,Measure.map_map measurable_snd hV] at H
      exact H
    have he:Prod.mk s ⁻¹' renewalStateContinue C w=G ⁻¹' A:=by
      ext p
      change (s∈renewalReleaseLive C w∧renewalStaticTime C (G p)≠⊤∧
          renewalActualOpenAt (renewalStaticNextState C (s.1+(h:ℝ)) (G p)).1 w)↔_
      simp only [hs,true_and,A,mem_preimage,renewalStaticSelected,mem_setOf_eq]
    have hFB:F=B∘G:=by
      funext p
      rfl
    have hMark:=actual_state_future_bind (Measure.map L P) P
      (fun y=>K y) (Kernel.measurable K) B hB hA
      (fun y=>renewalStaticSelectedFrame_law hC hNE w _ y)
    have hOut:Measure.map F (P.restrict (Prod.mk s ⁻¹' renewalStateContinue C w))=
        ((Measure.map L P).bind (fun y=>K y)).prod P:=by
      rw [he,hFB,←Measure.map_map hB hG,←Measure.restrict_map hG hA,hLaw]
      exact hMark
    have hMarg:renewalCompactReleaseKernel C hC w s=(Measure.map L P).bind (fun y=>K y):=by
      have H:=congrArg (Measure.map Prod.fst) hOut
      rw [Measure.map_map measurable_fst hF,Measure.map_fst_prod,measure_univ,one_smul] at H
      rw [renewalCompactReleaseKernel_as_map hC w s]
      exact H
    rw [←hMarg] at hOut
    exact hOut
  · have he:Prod.mk s ⁻¹' renewalStateContinue C w=∅:=by
      ext p;simp [renewalStateContinue,hs]
    rw [he,Measure.restrict_empty,Measure.map_zero,renewalCompactReleaseKernel_as_map hC w s,
      he,Measure.restrict_empty,Measure.map_zero,Measure.zero_prod]

end Caloric.Actual
