import Caloric.ActualLabelEnergyContraction

/-! True live tail at a fixed full clock realization, retaining
the input time and the actual physical exit record. The Markov
location kernel is exactly the law of the sampled quantile with
its original retraction; no conditional atomless or support
assumption is introduced. The physical open gate is explicit
and commutes with the path integral. This prepares the exact
physical-to-normalized Lemma7 transport; source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1100000

def renewalFixedSpatialKernel {n:ℕ}(K:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(w:RenewalFamily (n+1)):Kernel ℝ (Spatial 1):=
  (K.comap (fun t=>(w,t)) (measurable_const.prodMk measurable_id)).map
    (renewalScalarPoint∘renewalGroupRetract (renewalScalarCarrier C) x₀)

theorem renewalFixedSpatialKernel_markov {n:ℕ}(K:Kernel (RenewalIncomingParam n) ℝ)
    [IsMarkovKernel K]{C:Set (Spatial 1)}(hC:MeasurableSet C)(x₀:ℝ)(w:RenewalFamily (n+1)):
    IsMarkovKernel (renewalFixedSpatialKernel K C x₀ w):=by
  let Q:=K.comap (fun t:ℝ=>(w,t)) (measurable_const.prodMk measurable_id)
  letI:IsMarkovKernel Q:=Kernel.IsMarkovKernel.comap K (measurable_const.prodMk measurable_id)
  exact Kernel.IsMarkovKernel.map Q (renewalScalarPoint_continuous.measurable.comp
    (renewalGroupRetract_measurable (renewalScalarCarrier_measurable hC) x₀))

theorem renewalFixedSpatialKernel_actual_law {n:ℕ}(K:Kernel (RenewalIncomingParam n) ℝ)
    [IsMarkovKernel K]{C:Set (Spatial 1)}(hC:MeasurableSet C)(x₀:ℝ)(w:RenewalFamily (n+1))(t:ℝ):
    Measure.map (fun u=>renewalScalarPoint
      (renewalKernelGroupQuantile K (renewalScalarCarrier C) x₀ ((w,t),u))) renewalUnitUniform=
      renewalFixedSpatialKernel K C x₀ w t:=by
  let G:=renewalScalarCarrier C
  let R:=renewalScalarPoint∘renewalGroupRetract G x₀
  let Q:ℝ→ℝ:=fun u=>renewalKernelQuantile K ((w,t),u)
  have hQ:Measurable Q:=(renewalKernelQuantile_measurable K).comp (measurable_const.prodMk measurable_id)
  have hR:Measurable R:=renewalScalarPoint_continuous.measurable.comp
    (renewalGroupRetract_measurable (renewalScalarCarrier_measurable hC) x₀)
  change Measure.map (R∘Q) renewalUnitUniform=_
  rw [←Measure.map_map hR hQ]
  change Measure.map R (Measure.map (fun u=>renewalKernelQuantile K ((w,t),u)) renewalUnitUniform)=_
  rw [renewalKernelQuantile_law K (w,t),renewalFixedSpatialKernel,Kernel.map_apply _ hR]
  rfl

/-- Test the entire actual finite hit law using a nonnegative
measurable function, with arbitrary physical input location. -/
theorem actualPhysicalHitKernel_test {d:ℕ}{D:Set (SpaceTime d)}(hD:IsOpen D)
    (z:SpaceTime d)(H:SpaceTime d→ℝ≥0∞)(hH:Measurable H):
    (∫⁻y,H y∂actualPhysicalHitKernel hD z)=
      ∫⁻p,(if exitTime .forward D z p≠⊤ then H (actualPhysicalExitRecord D (z,p)) else 0)
        ∂wienerMeasure d:=by
  let R:SpatialPath d→SpaceTime d:=fun p=>actualPhysicalExitRecord D (z,p)
  have hR:Measurable R:=(actualPhysicalExitRecord_measurable hD).comp
    (measurable_const.prodMk measurable_id)
  rw [actualPhysicalHitKernel_measure hD z,lintegral_map hH hR,
    ←lintegral_indicator (finiteExitSet_measurable hD z)]
  apply lintegral_congr
  intro p
  by_cases hp:exitTime .forward D z p≠⊤
  · rw [indicator_of_mem (show p∈finiteExitSet .forward D z from hp),if_pos hp]
  · rw [indicator_of_notMem (show p∉finiteExitSet .forward D z from hp),if_neg hp]

def renewalFixedOpenTime {n:ℕ}(B:ℕ)(a:ℝ≥0)(w:RenewalFamily (n+1)):Set ℝ:=
  {t|renewalActualOpenAt (t/renewalListScale B a n) (w (Fin.last n))}

theorem renewalFixedOpenTime_measurable {n:ℕ}(B:ℕ)(a:ℝ≥0)(w:RenewalFamily (n+1)):
    MeasurableSet (renewalFixedOpenTime B a w):=
  ((measurable_id.div_const _).prodMk measurable_const) renewalActualOpenAt_joint_measurable

def renewalReportPhysicalState (z:RenewalReleaseState):SpaceTime 1:=
  (z.2,timeMake z.1)

theorem renewalReportPhysicalState_measurable:Measurable renewalReportPhysicalState:=
  measurable_snd.prodMk (continuous_timeMake.measurable.comp measurable_fst)

theorem renewalExperimentRecord_physical {n:ℕ}(B:ℕ)(a:ℝ≥0)
    (K:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)(m:ℕ)
    (v:RenewalExperiment n):
    renewalReportPhysicalState (renewalExperimentRecord B a K C x₀ m v).2=
      actualPhysicalExitRecord (renewalTailDomain B a v.1 C m)
        ((renewalIncomingPoint K C x₀ v,timeMake v.2.1),v.2.2.2):=by
  unfold renewalReportPhysicalState renewalExperimentRecord actualPhysicalExitRecord trajectory
    renewalExperimentElapsed renewalTailRunTime physicalPos clockTime
  simp only [timeValue_make,ENNReal.coe_toNNReal_eq_toReal]

/-- Exact fixed-environment open-gated joint law via actual
physical hit kernel. The input-location law may depend on all
past phases and time, and may be singular. -/
theorem renewalFixedLiveTail_integral {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(m:ℕ)(w:RenewalFamily (n+1))
    (H:SpaceTime 1×ℝ→ℝ≥0∞)(hH:Measurable H):
    let D:=renewalTailDomain B a w C m
    let hD:=renewalTailDomain_open B a w hC m
    (∫⁻z,H z∂actualPhysicalJointHit hD (volume.restrict (renewalFixedOpenTime B a w))
      (renewalFixedSpatialKernel K C x₀ w))=
      ∫⁻t,∫⁻u,∫⁻p,
        if (w,t,u,p)∈renewalExperimentLiveTail B a K C x₀ m then
          H (renewalReportPhysicalState (renewalExperimentRecord B a K C x₀ m (w,t,u,p)).2,t)
        else 0
      ∂wienerMeasure 1∂renewalUnitUniform∂(volume:Measure ℝ):=by
  intro D hD
  let V:=renewalFixedOpenTime B a w
  let J:=renewalFixedSpatialKernel K C x₀ w
  have hV:=renewalFixedOpenTime_measurable B a w
  letI:IsMarkovKernel J:=renewalFixedSpatialKernel_markov K hC.measurableSet x₀ w
  rw [actualPhysicalJointHit_lintegral hD _ J H hH,←lintegral_indicator hV]
  apply lintegral_congr
  intro t
  by_cases ht:t∈V
  · rw [indicator_of_mem ht]
    let Q:ℝ→Spatial 1:=fun u=>renewalScalarPoint
      (renewalKernelGroupQuantile K (renewalScalarCarrier C) x₀ ((w,t),u))
    have hQ:Measurable Q:=renewalScalarPoint_continuous.measurable.comp
      ((renewalKernelGroupQuantile_measurable K (renewalScalarCarrier_measurable hC.measurableSet) x₀).comp
        (measurable_const.prodMk measurable_id))
    let F:Spatial 1→ℝ≥0∞:=fun x=>∫⁻y,H (y,t)∂actualPhysicalHitKernel hD (x,timeMake t)
    have hF:Measurable F:=((hH.comp (measurable_id.prodMk measurable_const)).lintegral_kernel
      (κ:=actualPhysicalHitKernel hD)).comp
        (measurable_id.prodMk measurable_const)
    change (∫⁻x,F x∂J t)=_
    rw [←renewalFixedSpatialKernel_actual_law K hC.measurableSet x₀ w t,lintegral_map hF hQ]
    apply lintegral_congr
    intro u
    unfold F
    rw [actualPhysicalHitKernel_test hD (Q u,timeMake t)
      (fun y=>H (y,t)) (hH.comp (measurable_id.prodMk measurable_const))]
    apply lintegral_congr
    intro p
    have hOpen:renewalActualOpenAt (t/renewalListScale B a n) (w (Fin.last n)):=ht
    by_cases he:renewalExperimentElapsed B a K C x₀ m (w,t,u,p)=⊤
    · have hN:(w,t,u,p)∉renewalExperimentLiveTail B a K C x₀ m:=fun h=>h.2 he
      have hExit:exitTime .forward D (Q u,timeMake t) p=⊤:=he
      rw [if_neg (not_not_intro hExit),if_neg hN]
    · have hY:(w,t,u,p)∈renewalExperimentLiveTail B a K C x₀ m:=⟨hOpen,he⟩
      have hExit:exitTime .forward D (Q u,timeMake t) p≠⊤:=he
      rw [if_pos hExit,if_pos hY,renewalExperimentRecord_physical]
      rfl
  · rw [indicator_of_notMem ht]
    have hN(u:ℝ)(p:SpatialPath 1):(w,t,u,p)∉renewalExperimentLiveTail B a K C x₀ m:=
      fun h=>ht h.1
    simp_rw [if_neg (hN _ _),lintegral_zero]

end Caloric.Actual
