import Caloric.ActualReleasePhaseJoint
import Caloric.ActualGeometricSubkernel

/-! Actual parameter-dependent repeated physical release kernels.
Each iterate equals the original fixed-clock release submeasure from
its true initial state; all-real time shift covaries the entire
measurable state law, not only its expected mass. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function

/-- Iterate the actual restart while retaining the SAME clock phase. -/
def renewalPhaseReleaseIterate (C:Set (Spatial 1))(hC:IsClosed C):ℕ → Kernel (RenewalPhase×RenewalReleaseState) RenewalReleaseState
  | 0=>Kernel.deterministic Prod.snd measurable_snd
  | n+1=>renewalParameterizedReleaseKernel C hC ∘ₖ
      (Kernel.deterministic Prod.fst measurable_fst ×ₖ renewalPhaseReleaseIterate C hC n)

instance renewalPhaseReleaseIterate_finite (C:Set (Spatial 1))(hC:IsClosed C)(n:ℕ):
    IsFiniteKernel (renewalPhaseReleaseIterate C hC n):=by
  induction n with
  | zero=>rw [renewalPhaseReleaseIterate];infer_instance
  | succ n ih=>letI:=ih;rw [renewalPhaseReleaseIterate];infer_instance

lemma renewalPhaseReleaseIterate_section {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase)(s:RenewalReleaseState)(n:ℕ):
    renewalPhaseReleaseIterate C hC n (w,s)=
      iterateSubkernel (renewalCompactReleaseKernel C hC w) (Measure.dirac s) n:=by
  induction n with
  | zero=>rw [renewalPhaseReleaseIterate,Kernel.deterministic_apply,iterateSubkernel_zero]
  | succ n ih=>
    let μ:=iterateSubkernel (renewalCompactReleaseKernel C hC w) (Measure.dirac s) n
    letI:IsFiniteMeasure μ:=by unfold μ;rw [←ih];infer_instance
    let F(y:RenewalReleaseState):RenewalPhase×RenewalReleaseState:=(w,y)
    have hF:Measurable F:=measurable_const.prodMk measurable_id
    rw [renewalPhaseReleaseIterate,Kernel.comp_apply,Kernel.prod_apply,Kernel.deterministic_apply,ih,
      Measure.dirac_prod]
    change (Measure.map F μ).bind (renewalParameterizedReleaseKernel C hC)=_
    rw [Measure.bind_map hF.aemeasurable (Kernel.measurable _).aemeasurable,iterateSubkernel_succ]
    congr 1
    funext y
    exact renewalParameterizedReleaseKernel_section hC w y

/-- Fixed-clock actual nth release with translated incoming time. -/
theorem renewalPhaseReleaseIterate_translate {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase)(h:ℝ)(s:RenewalReleaseState)(n:ℕ):
    renewalPhaseReleaseIterate C hC n (renewalPhaseShift h w,renewalReleaseStateTranslate h s)=
      Measure.map (renewalReleaseStateTranslate h) (renewalPhaseReleaseIterate C hC n (w,s)):=by
  simp_rw [renewalPhaseReleaseIterate_section hC]
  let F:=renewalReleaseStateTranslate h
  have hF:Measurable F:=renewalReleaseStateTranslate_measurable h
  let A:=renewalCompactReleaseKernel C hC (renewalPhaseShift h w)
  let B:=renewalCompactReleaseKernel C hC w
  induction n with
  | zero=>rw [iterateSubkernel_zero,iterateSubkernel_zero,Measure.map_dirac' hF]
  | succ n ih=>
    rw [iterateSubkernel_succ,iterateSubkernel_succ,ih,Measure.bind_map hF.aemeasurable (Kernel.measurable A).aemeasurable,
      Measure.map_bind (Kernel.measurable B).aemeasurable hF.aemeasurable]
    congr 1
    funext y
    exact renewalCompactReleaseKernel_translate hC w h y

/-- Iterate from a general finite/s-finite positive measure, by the
measurable family of its actual single-state iterates. -/
lemma renewalPhaseReleaseIterate_bind_eq {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase)
    (μ:Measure RenewalReleaseState)(n:ℕ):
    μ.bind (fun s=>renewalPhaseReleaseIterate C hC n (w,s))=
      iterateSubkernel (renewalCompactReleaseKernel C hC w) μ n:=by
  let F(s:RenewalReleaseState):RenewalPhase×RenewalReleaseState:=(w,s)
  have hF:Measurable F:=measurable_const.prodMk measurable_id
  have hK(j:ℕ):Measurable (fun s=>renewalPhaseReleaseIterate C hC j (w,s)):=
    (Kernel.measurable _).comp hF
  induction n with
  | zero=>
    simp_rw [renewalPhaseReleaseIterate,Kernel.deterministic_apply,iterateSubkernel_zero]
    exact Measure.bind_dirac
  | succ n ih=>
    have he(s:RenewalReleaseState):renewalPhaseReleaseIterate C hC (n+1) (w,s)=
        (renewalPhaseReleaseIterate C hC n (w,s)).bind (renewalCompactReleaseKernel C hC w):=by
      rw [renewalPhaseReleaseIterate_section hC,renewalPhaseReleaseIterate_section hC,iterateSubkernel_succ]
    simp_rw [he]
    rw [←Measure.bind_bind (hK n).aemeasurable (Kernel.measurable (renewalCompactReleaseKernel C hC w)).aemeasurable,
      ih,iterateSubkernel_succ]

end Caloric.Actual
