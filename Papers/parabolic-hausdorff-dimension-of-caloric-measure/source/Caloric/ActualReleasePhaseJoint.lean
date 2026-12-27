import Caloric.ActualRenewalReleaseKernel
import Caloric.ActualPairContactKernel

/-! Jointly measurable actual release-to-release kernel, and true
translation covariance of the same Wiener increment path. This is
not an assumed stationary point process; the covariance is proved
from the physical residual and the exact real accepted next state. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 750000

abbrev RenewalPhaseRelease:=RenewalPhase×RenewalReleaseSample

def renewalJointResidual (v:RenewalPhaseRelease):ℝ≥0:=renewalStateResidual v.1 v.2.1

lemma renewalJointResidual_measurable:Measurable renewalJointResidual:=by
  let g(v:RenewalPhaseRelease):ℝ×RenewalPhase:=(v.2.1.1,v.1)
  have hg:Measurable g:=measurable_snd.fst.fst.prodMk measurable_fst
  let R:= (fun z:ℝ×RenewalPhase=>renewalResidualOpen z.1 z.2)∘g
  have hR:Measurable R:=renewalResidualOpen_joint_measurable.comp hg
  change Measurable (Real.toNNReal∘R)
  exact continuous_real_toNNReal.measurable.comp hR

lemma renewalJointClosure_measurable:Measurable (fun v:RenewalPhaseRelease=>renewalStateClosure v.1 v.2):=by
  let H:=renewalJointResidual
  have hH:Measurable H:=renewalJointResidual_measurable
  let E(v:RenewalPhaseRelease):Spatial 1:=v.2.2 (H v)
  have hE:Measurable E:=continuous_eval.measurable.comp (measurable_snd.snd.prodMk hH)
  change Measurable (fun v:RenewalPhaseRelease=>(v.2.1.2+√(2:ℝ)•E v,timeMake 0))
  exact (measurable_snd.fst.snd.add (hE.const_smul (√(2:ℝ)))).prodMk measurable_const

lemma renewalJointShift_measurable:Measurable (fun v:RenewalPhaseRelease=>renewalStateShift v.1 v.2):=
  (spatialPathShift_joint_continuous 1).measurable.comp (renewalJointResidual_measurable.prodMk measurable_snd.snd)

lemma renewalJointStaticReturn_measurable {C:Set (Spatial 1)}(hC:IsClosed C):
    Measurable (fun v:RenewalPhaseRelease=>renewalStateStaticReturn C v.1 v.2):=by
  let F(v:RenewalPhaseRelease):SpaceTime 1×SpatialPath 1:=(renewalStateClosure v.1 v.2,renewalStateShift v.1 v.2)
  have hF:Measurable F:=renewalJointClosure_measurable.prodMk renewalJointShift_measurable
  change Measurable ((fun z:SpaceTime 1×SpatialPath 1=>renewalCompactReturnTime C z.1 z.2)∘F)
  exact (renewalCompactReturnTime_joint_measurable hC).comp hF

lemma renewalJointNext_measurable {C:Set (Spatial 1)}(hC:IsClosed C):
    Measurable (fun v:RenewalPhaseRelease=>renewalStateNext C v.1 v.2):=by
  let R(v:RenewalPhaseRelease):ℝ≥0∞:=renewalStateStaticReturn C v.1 v.2
  let H:=renewalJointResidual
  have hR:Measurable R:=renewalJointStaticReturn_measurable hC
  have hH:Measurable H:=renewalJointResidual_measurable
  let Hreal(v:RenewalPhaseRelease):ℝ:=(H v:ℝ)
  have hHreal:Measurable Hreal:=NNReal.continuous_coe.measurable.comp hH
  let T₀(v:RenewalPhaseRelease):ℝ:=v.2.1.1
  have hT₀:Measurable T₀:=measurable_snd.fst.fst
  let T:RenewalPhaseRelease → ℝ:=T₀+Hreal+(ENNReal.toReal∘R)
  have hT:Measurable T:=(hT₀.add hHreal).add (ENNReal.measurable_toReal.comp hR)
  let F(v:RenewalPhaseRelease):((SpaceTime 1×SpatialPath 1)×ℝ≥0):=
    ((renewalStateClosure v.1 v.2,renewalStateShift v.1 v.2),(R v).toNNReal)
  have hF:Measurable F:=(renewalJointClosure_measurable.prodMk renewalJointShift_measurable).prodMk
    (ENNReal.measurable_toNNReal.comp hR)
  let G(q:(SpaceTime 1×SpatialPath 1)×ℝ≥0):Spatial 1:=(trajectory .forward q.1.1 q.1.2 q.2).1
  have hG:Measurable G:=(actual_trajectory_all_continuous .forward).measurable.fst
  change Measurable (fun v:RenewalPhaseRelease=>(T v,(G∘F) v))
  exact hT.prodMk (hG.comp hF)

lemma renewalJointContinue_measurable {C:Set (Spatial 1)}(hC:IsClosed C):
    MeasurableSet {v:RenewalPhaseRelease|v.2∈renewalStateContinue C v.1}:=by
  let F(v:RenewalPhaseRelease):ℝ×RenewalPhase:=(v.2.1.1,v.1)
  let G(v:RenewalPhaseRelease):ℝ×RenewalPhase:=((renewalStateNext C v.1 v.2).1,v.1)
  have hF:Measurable F:=measurable_snd.fst.fst.prodMk measurable_fst
  have hG:Measurable G:=(renewalJointNext_measurable hC).fst.prodMk measurable_fst
  exact ((measurable_snd.fst.snd hC.measurableSet).inter (hF renewalActualOpenAt_joint_measurable)).inter
    ((measurableSet_eq_fun (renewalJointStaticReturn_measurable hC) measurable_const).compl.inter
      (hG renewalActualOpenAt_joint_measurable))

lemma renewal_releaseEvent_joint_measurable {C:Set (Spatial 1)}(hC:IsClosed C):
    MeasurableSet {v:(RenewalPhase×RenewalReleaseState)×SpatialPath 1|
      (v.1.2,v.2)∈renewalStateContinue C v.1.1}:=
  (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) (renewalJointContinue_measurable hC)

/-- Named reindexing and next-state map prevent reducible
function elaboration from obscuring the actual kernel section. -/
abbrev RenewalPhaseInputSample:=(RenewalPhase×RenewalReleaseState)×SpatialPath 1

def renewalParamNext (C:Set (Spatial 1))(v:RenewalPhaseInputSample):RenewalReleaseState:=
  renewalStateNext C v.1.1 (v.1.2,v.2)
lemma renewalParamNext_measurable {C:Set (Spatial 1)}(hC:IsClosed C):Measurable (renewalParamNext C):=by
  let F(v:RenewalPhaseInputSample):RenewalPhaseRelease:=(v.1.1,(v.1.2,v.2))
  have hF:Measurable F:=measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  change Measurable ((fun v:RenewalPhaseRelease=>renewalStateNext C v.1 v.2)∘F)
  exact (renewalJointNext_measurable hC).comp hF

def renewalParamContinue (C:Set (Spatial 1)):Set RenewalPhaseInputSample:=
  {v|(v.1.2,v.2)∈renewalStateContinue C v.1.1}
lemma renewalParamContinue_measurable {C:Set (Spatial 1)}(hC:IsClosed C):MeasurableSet (renewalParamContinue C):=
  renewal_releaseEvent_joint_measurable hC

/-- Actual measurable release kernel with parameter w retained. -/
def renewalParameterizedReleaseKernel (C:Set (Spatial 1))(hC:IsClosed C):
    Kernel (RenewalPhase×RenewalReleaseState) RenewalReleaseState:=
  ((Kernel.id ×ₖ Kernel.const (RenewalPhase×RenewalReleaseState) (wienerMeasure 1)).restrict
    (renewalParamContinue_measurable hC)).map (renewalParamNext C)

instance renewalParameterizedReleaseKernel_finite (C:Set (Spatial 1))(hC:IsClosed C):
    IsFiniteKernel (renewalParameterizedReleaseKernel C hC):=by unfold renewalParameterizedReleaseKernel;infer_instance

/-- Abstract actual measure section for any measurable path event
and physical output. This can be reused without unfolding a
particular large Wiener-state type in the tactic. -/
lemma actual_parameterized_path_apply {S X Y:Type*}[MeasurableSpace S][MeasurableSpace X][MeasurableSpace Y]
    (P:Measure X)[SFinite P]{A:Set (S×X)}(hA:MeasurableSet A){F:S×X→Y}(hF:Measurable F)
    (s:S){B:Set Y}(hB:MeasurableSet B):
    (((Kernel.id ×ₖ Kernel.const S P).restrict hA).map F) s B=P {p|(s,p)∈A∧F (s,p)∈B}:=by
  rw [Kernel.map_apply' _ hF s hB,Kernel.restrict_apply' _ _ _ (hF hB),
    Kernel.id_prod_apply' _ _ ((hF hB).inter hA),Kernel.const_apply]
  congr 1
  ext p
  exact and_comm

lemma renewalParameterizedReleaseKernel_section {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase)(s:RenewalReleaseState):
    renewalParameterizedReleaseKernel C hC (w,s)=renewalCompactReleaseKernel C hC w s:=by
  ext B hB
  have h:=actual_parameterized_path_apply (wienerMeasure 1) (renewalParamContinue_measurable hC)
    (renewalParamNext_measurable hC) (w,s) hB
  change renewalParameterizedReleaseKernel C hC (w,s) B=
    (wienerMeasure 1) {p|(s,p)∈renewalStateContinue C w ∧ renewalStateNext C w (s,p)∈B} at h
  exact h.trans (renewalCompactReleaseKernel_apply hC w s hB).symm

/-- Moving time origin by h does not change the physical marked
increment; only the time coordinate of the next state translates. -/
def renewalReleaseStateTranslate (h:ℝ)(s:RenewalReleaseState):RenewalReleaseState:=(s.1-h,s.2)

lemma renewalReleaseStateTranslate_measurable (h:ℝ):Measurable (renewalReleaseStateTranslate h):=
  (measurable_fst.sub measurable_const).prodMk measurable_snd

lemma renewalResidualOpen_translate (w:RenewalPhase)(h t:ℝ):
    renewalResidualOpen (t-h) (renewalPhaseShift h w)=renewalResidualOpen t w:=by
  unfold renewalResidualOpen renewalHistory renewalPastView
  rw [renewalPhaseShift_add,show h+(t-h)=t by ring]

lemma renewalStateResidual_translate (w:RenewalPhase)(h:ℝ)(s:RenewalReleaseState):
    renewalStateResidual (renewalPhaseShift h w) (renewalReleaseStateTranslate h s)=renewalStateResidual w s:=by
  unfold renewalStateResidual renewalReleaseStateTranslate
  rw [renewalResidualOpen_translate]

lemma renewalStateClosure_translate (w:RenewalPhase)(h:ℝ)(v:RenewalReleaseSample):
    renewalStateClosure (renewalPhaseShift h w) (renewalReleaseStateTranslate h v.1,v.2)=renewalStateClosure w v:=by
  unfold renewalStateClosure
  rw [renewalStateResidual_translate]
  rfl

lemma renewalStateShift_translate (w:RenewalPhase)(h:ℝ)(v:RenewalReleaseSample):
    renewalStateShift (renewalPhaseShift h w) (renewalReleaseStateTranslate h v.1,v.2)=renewalStateShift w v:=by
  unfold renewalStateShift
  rw [renewalStateResidual_translate]

lemma renewalStateStaticReturn_translate (C:Set (Spatial 1))(w:RenewalPhase)(h:ℝ)(v:RenewalReleaseSample):
    renewalStateStaticReturn C (renewalPhaseShift h w) (renewalReleaseStateTranslate h v.1,v.2)=renewalStateStaticReturn C w v:=by
  unfold renewalStateStaticReturn
  rw [renewalStateClosure_translate,renewalStateShift_translate]

lemma renewalStateNext_translate (C:Set (Spatial 1))(w:RenewalPhase)(h:ℝ)(v:RenewalReleaseSample):
    renewalStateNext C (renewalPhaseShift h w) (renewalReleaseStateTranslate h v.1,v.2)=
      renewalReleaseStateTranslate h (renewalStateNext C w v):=by
  unfold renewalStateNext
  rw [renewalStateStaticReturn_translate,renewalStateClosure_translate,renewalStateShift_translate,renewalStateResidual_translate]
  unfold renewalReleaseStateTranslate
  congr 1
  ring

lemma renewalStateContinue_translate (C:Set (Spatial 1))(w:RenewalPhase)(h:ℝ)(v:RenewalReleaseSample):
    (renewalReleaseStateTranslate h v.1,v.2)∈renewalStateContinue C (renewalPhaseShift h w)↔v∈renewalStateContinue C w:=by
  change ((renewalReleaseStateTranslate h v.1∈renewalReleaseLive C (renewalPhaseShift h w))∧
    renewalStateStaticReturn C (renewalPhaseShift h w) (renewalReleaseStateTranslate h v.1,v.2)≠⊤∧
    renewalActualOpenAt (renewalStateNext C (renewalPhaseShift h w) (renewalReleaseStateTranslate h v.1,v.2)).1 (renewalPhaseShift h w))↔_
  rw [renewalStateStaticReturn_translate,renewalStateNext_translate]
  unfold renewalStateContinue renewalReleaseLive renewalReleaseStateTranslate
  simp only [mem_setOf_eq,renewalActualOpenAt_covariance]
  rw [show h+(v.1.1-h)=v.1.1 by ring,show h+((renewalStateNext C w v).1-h)=(renewalStateNext C w v).1 by ring]

/-- Literal all-real covariance of the actual restart law. -/
theorem renewalCompactReleaseKernel_translate {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase)(h:ℝ)(s:RenewalReleaseState):
    renewalCompactReleaseKernel C hC (renewalPhaseShift h w) (renewalReleaseStateTranslate h s)=
      Measure.map (renewalReleaseStateTranslate h) (renewalCompactReleaseKernel C hC w s):=by
  ext B hB
  rw [renewalCompactReleaseKernel_apply hC _ _ hB,Measure.map_apply (renewalReleaseStateTranslate_measurable h) hB,
    renewalCompactReleaseKernel_apply hC w s ((renewalReleaseStateTranslate_measurable h) hB)]
  congr 1;ext p
  change ((renewalReleaseStateTranslate h s,p)∈renewalStateContinue C (renewalPhaseShift h w)∧
    renewalStateNext C (renewalPhaseShift h w) (renewalReleaseStateTranslate h s,p)∈B)↔
      ((s,p)∈renewalStateContinue C w∧renewalReleaseStateTranslate h (renewalStateNext C w (s,p))∈B)
  rw [renewalStateContinue_translate C w h (s,p),renewalStateNext_translate C w h (s,p)]

end Caloric.Actual
