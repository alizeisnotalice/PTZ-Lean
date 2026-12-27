import Caloric.ActualRenewalFixedLiveTail

/-! Ensemble disintegration of the actual live-tail joint measures,
including environment and true full input label. Fubini through
discarded prefix and retained active clock list does not replace
a conditional location kernel by an independent location.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

def renewalPhysicalToReleaseState (z:SpaceTime 1):RenewalReleaseState:=
  (timeValue z.2,z.1)

theorem renewalPhysicalToReleaseState_measurable:Measurable renewalPhysicalToReleaseState:=
  continuous_timeValue.measurable.comp measurable_snd |>.prodMk measurable_fst

theorem renewalPhysicalToReleaseState_inverse (z:RenewalReleaseState):
    renewalPhysicalToReleaseState (renewalReportPhysicalState z)=z:=by
  exact Prod.ext rfl rfl

variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

/-- Arbitrary full input and output tests on the original actual
live tail, as the integral of its exact fixed-environment
physical joint law. This is the precise conditional Fubini
interface to the analytic estimate for normalized tails. -/
theorem renewalActualJointLiveTail_integral {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(m:ℕ)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(J:RenewalIncomingParam n→X)
    (hL:Measurable L)(hJ:Measurable J)(H:Y×X→ℝ≥0∞)(hH:Measurable H):
    let T(w:RenewalFamily (n+1)):=renewalTailDomain_open B a w hC m
    (∫⁻z,H z∂renewalActualJointLiveTail (B:=B) a K C x₀ m L J)=
      ∫⁻w,(∫⁻v,H (L (w,renewalPhysicalToReleaseState v.1),J (w,v.2))
        ∂actualPhysicalJointHit (T w) (volume.restrict (renewalFixedOpenTime B a w))
          (renewalFixedSpatialKernel K C x₀ w))∂renewalEnvironment (n+1):=by
  intro T
  let A:=renewalExperimentLiveTail B a K C x₀ m
  let F:RenewalExperiment n→Y×X:=fun v=>(L (renewalExperimentRecord B a K C x₀ m v),
    J (renewalExperimentParam v))
  let Q:RenewalExperiment n→ℝ≥0∞:=fun v=>if v∈A then H (F v) else 0
  have hA:=renewalExperimentLiveTail_measurable hB ha K hC x₀ m
  have hF:Measurable F:=(hL.comp (renewalExperimentRecord_measurable hB ha K hC x₀ m)).prodMk
    (hJ.comp (renewalExperimentParam_measurable n))
  have hQ:Measurable Q:=Measurable.ite hA (hH.comp hF) measurable_const
  change (∫⁻z,H z∂Measure.map F ((renewalExperimentLaw n).restrict A))=_
  rw [lintegral_map hH hF,←lintegral_indicator hA]
  have he:A.indicator (H∘F)=Q:=by
    funext v
    by_cases h:v∈A
    · rw [indicator_of_mem h];exact (if_pos h).symm
    · rw [indicator_of_notMem h];exact (if_neg h).symm
  change (∫⁻v,(A.indicator (H∘F)) v∂renewalExperimentLaw n)=_
  rw [he,renewal_experiment_Fubini Q hQ]
  apply lintegral_congr
  intro w
  let G:SpaceTime 1×ℝ→ℝ≥0∞:=fun v=>
    H (L (w,renewalPhysicalToReleaseState v.1),J (w,v.2))
  have hG:Measurable G:=hH.comp ((hL.comp
    (measurable_const.prodMk (renewalPhysicalToReleaseState_measurable.comp measurable_fst))).prodMk
    (hJ.comp (measurable_const.prodMk measurable_snd)))
  change _=∫⁻v,G v∂actualPhysicalJointHit (T w)
    (volume.restrict (renewalFixedOpenTime B a w)) (renewalFixedSpatialKernel K C x₀ w)
  rw [renewalFixedLiveTail_integral hB ha K hC x₀ m w G hG]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro p
  by_cases hv:(w,t,u,p)∈renewalExperimentLiveTail B a K C x₀ m
  · simp only [Q,A,if_pos hv,G,renewalPhysicalToReleaseState_inverse,F,
      renewalExperimentParam,renewalExperimentRecord]
  · simp only [Q,A,if_neg hv]

/-- The exact fixed-environment integrand is jointly measurable
in all old/new phases; the Fubini identity is therefore valid
after the actual independent discarded-prefix/retained-tail split. -/
theorem renewalActualJointLiveTail_integrand_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(m:ℕ)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(J:RenewalIncomingParam n→X)
    (hL:Measurable L)(hJ:Measurable J)(H:Y×X→ℝ≥0∞)(hH:Measurable H):
    Measurable (fun w=>∫⁻v,H (L (w,renewalPhysicalToReleaseState v.1),J (w,v.2))
      ∂actualPhysicalJointHit (renewalTailDomain_open B a w hC m)
        (volume.restrict (renewalFixedOpenTime B a w)) (renewalFixedSpatialKernel K C x₀ w)):=by
  let A:=renewalExperimentLiveTail B a K C x₀ m
  let F:RenewalExperiment n→Y×X:=fun v=>(L (renewalExperimentRecord B a K C x₀ m v),
    J (renewalExperimentParam v))
  let Q:RenewalExperiment n→ℝ≥0∞:=fun v=>if v∈A then H (F v) else 0
  have hA:=renewalExperimentLiveTail_measurable hB ha K hC x₀ m
  have hF:Measurable F:=(hL.comp (renewalExperimentRecord_measurable hB ha K hC x₀ m)).prodMk
    (hJ.comp (renewalExperimentParam_measurable n))
  have hQ:Measurable Q:=Measurable.ite hA (hH.comp hF) measurable_const
  have he:(fun w=>∫⁻v,H (L (w,renewalPhysicalToReleaseState v.1),J (w,v.2))
      ∂actualPhysicalJointHit (renewalTailDomain_open B a w hC m)
        (volume.restrict (renewalFixedOpenTime B a w)) (renewalFixedSpatialKernel K C x₀ w))=
      (fun w=>∫⁻e,Q (w,e)∂renewalInputExternalLaw):=by
    funext w
    let G:SpaceTime 1×ℝ→ℝ≥0∞:=fun v=>H (L (w,renewalPhysicalToReleaseState v.1),J (w,v.2))
    have hG:Measurable G:=hH.comp ((hL.comp
      (measurable_const.prodMk (renewalPhysicalToReleaseState_measurable.comp measurable_fst))).prodMk
      (hJ.comp (measurable_const.prodMk measurable_snd)))
    change (∫⁻v,G v∂actualPhysicalJointHit (renewalTailDomain_open B a w hC m)
      (volume.restrict (renewalFixedOpenTime B a w)) (renewalFixedSpatialKernel K C x₀ w))=_
    have hW:Measurable (fun e:RenewalInputExternal=>Q (w,e)):=hQ.comp (measurable_const.prodMk measurable_id)
    rw [renewalFixedLiveTail_integral hB ha K hC x₀ m w G hG,renewalInputExternalLaw,
      lintegral_prod _ hW.aemeasurable]
    apply lintegral_congr
    intro t
    have hT:Measurable (fun e:ℝ×SpatialPath 1=>Q (w,t,e)):=
      hW.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hT.aemeasurable]
    apply lintegral_congr
    intro u
    apply lintegral_congr
    intro p
    by_cases hv:(w,t,u,p)∈renewalExperimentLiveTail B a K C x₀ m
    · simp only [Q,A,if_pos hv,G,renewalPhysicalToReleaseState_inverse,F,
        renewalExperimentParam,renewalExperimentRecord]
    · simp only [Q,A,if_neg hv]
  rw [he]
  exact hQ.lintegral_prod_right'

/-- Exact independent prefix-tail product for every genuine
live-tail joint integral. The input kernel may still depend on
the discarded-prefix realization; it is never dropped. -/
theorem renewalActualJointLiveTail_prefix_tail_integral {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ){m:ℕ}(hm:m≤n)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(J:RenewalIncomingParam n→X)
    (hL:Measurable L)(hJ:Measurable J)(H:Y×X→ℝ≥0∞)(hH:Measurable H):
    let w:(RenewalFamily m×RenewalFamily (n+1-m))→RenewalFamily (n+1):=renewalPrefixTailJoin hm
    (∫⁻z,H z∂renewalActualJointLiveTail (B:=B) a K C x₀ m L J)=
      ∫⁻p,∫⁻g,∫⁻v,H (L (w (p,g),renewalPhysicalToReleaseState v.1),J (w (p,g),v.2))
        ∂actualPhysicalJointHit (renewalTailDomain_open B a (w (p,g)) hC m)
          (volume.restrict (renewalFixedOpenTime B a (w (p,g))))
          (renewalFixedSpatialKernel K C x₀ (w (p,g)))
        ∂renewalEnvironment (n+1-m)∂renewalEnvironment m:=by
  intro w
  rw [renewalActualJointLiveTail_integral hB ha K hC x₀ m L J hL hJ H hH,
    renewalPrefixTailJoin_lintegral hm]
  exact lintegral_prod _ ((renewalActualJointLiveTail_integrand_measurable hB ha K hC x₀ m
    L J hL hJ H hH).comp (renewalPrefixTailJoin hm).measurable).aemeasurable

end Caloric.Actual
