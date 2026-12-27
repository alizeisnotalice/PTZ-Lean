import Caloric.ActualRenewalFirstTerminalDomination
import Caloric.ActualRenewalFixedLiveTail

/-! Test the genuine finite newest-run or other tail JOINT on all
Borel nonnegative functions. This differs from the live-tail
lemma by retaining instantaneous closed starts. Independently
fixed original input clock, time and uniform sample, followed
by the actual physical hit kernel. This exact identity underlies
the comparison with an isolated sibling's output. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

theorem renewalActualJointFiniteTail_test {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(m:ℕ)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(J:RenewalIncomingParam n→X)
    (hL:Measurable L)(hJ:Measurable J)(H:Y×X→ℝ≥0∞)(hH:Measurable H):
    (∫⁻z,H z∂renewalActualJointFiniteTail (B:=B) a K C x₀ m L J)=
      ∫⁻w,∫⁻t,∫⁻u,∫⁻z,H (L (w,(timeValue z.2,z.1)),J (w,t))
        ∂actualPhysicalHitKernel (renewalTailDomain_open B a w hC m)
          (renewalScalarPoint (renewalKernelGroupQuantile K (renewalScalarCarrier C) x₀ ((w,t),u)),timeMake t)
        ∂renewalUnitUniform∂(volume:Measure ℝ)∂renewalEnvironment (n+1):=by
  let E:=renewalExperimentFiniteTail B a K C x₀ m
  let R:RenewalExperiment n→Y×X:=fun v=>(L (renewalExperimentRecord B a K C x₀ m v),J (renewalExperimentParam v))
  have hE:=renewalExperimentFiniteTail_measurable hB ha K hC x₀ m
  have hR:Measurable R:=(hL.comp (renewalExperimentRecord_measurable hB ha K hC x₀ m)).prodMk
    (hJ.comp (renewalExperimentParam_measurable n))
  unfold renewalActualJointFiniteTail
  rw [lintegral_map hH hR,←lintegral_indicator hE]
  let Q:RenewalExperiment n→ℝ≥0∞:=E.indicator (H∘R)
  have hQ:Measurable Q:=(hH.comp hR).indicator hE
  change (∫⁻v,Q v∂renewalExperimentLaw n)=_
  rw [renewalExperimentLaw,lintegral_prod _ hQ.aemeasurable]
  apply lintegral_congr
  intro w
  have hw:Measurable (fun e:RenewalInputExternal=>Q (w,e)):=hQ.comp (measurable_const.prodMk measurable_id)
  rw [renewalInputExternalLaw,lintegral_prod _ hw.aemeasurable]
  apply lintegral_congr
  intro t
  have ht:Measurable (fun e:ℝ×SpatialPath 1=>Q (w,t,e)):=hw.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ ht.aemeasurable]
  apply lintegral_congr
  intro u
  let D:=renewalTailDomain B a w C m
  let s:SpaceTime 1:=(renewalScalarPoint (renewalKernelGroupQuantile K (renewalScalarCarrier C) x₀ ((w,t),u)),timeMake t)
  let F:SpaceTime 1→ℝ≥0∞:=fun z=>H (L (w,(timeValue z.2,z.1)),J (w,t))
  have hF:Measurable F:=hH.comp
    ((hL.comp (measurable_const.prodMk ((continuous_timeValue.measurable.comp measurable_snd).prodMk measurable_fst))).prodMk measurable_const)
  change (∫⁻p,Q (w,t,u,p)∂wienerMeasure 1)=∫⁻z,F z∂actualPhysicalHitKernel (renewalTailDomain_open B a w hC m) s
  rw [actualPhysicalHitKernel_test _ _ _ hF]
  apply lintegral_congr
  intro p
  have hτ:renewalExperimentElapsed B a K C x₀ m (w,t,u,p)=exitTime .forward D s p:=rfl
  by_cases he:exitTime .forward D s p≠⊤
  · have hIn:(w,t,u,p)∈E:=by change renewalExperimentElapsed B a K C x₀ m (w,t,u,p)≠⊤;rwa [hτ]
    rw [if_pos he]
    unfold Q
    rw [indicator_of_mem hIn]
    have hRecord:=renewalExperimentRecord_physical B a K C x₀ m (w,t,u,p)
    change _=actualPhysicalExitRecord D (s,p) at hRecord
    have hState:(timeValue (actualPhysicalExitRecord D (s,p)).2,(actualPhysicalExitRecord D (s,p)).1)=
        (renewalExperimentRecord B a K C x₀ m (w,t,u,p)).2:=by
      rw [←hRecord]
      simp [renewalReportPhysicalState]
    change H (L (renewalExperimentRecord B a K C x₀ m (w,t,u,p)),J (w,t))=
      H (L (w,(timeValue (actualPhysicalExitRecord D (s,p)).2,(actualPhysicalExitRecord D (s,p)).1)),J (w,t))
    rw [hState]
    rfl
  · have hNot:(w,t,u,p)∉E:=by change ¬renewalExperimentElapsed B a K C x₀ m (w,t,u,p)≠⊤;rwa [hτ]
    rw [if_neg he]
    unfold Q
    rw [indicator_of_notMem hNot]

end Caloric.Actual
