import Caloric.ActualRenewalLiveTailEnsemble

/-! Normalize exactly the physical live-tail joint law. The
youngest-open physical window becomes unit length, the actual
location kernel scales parabolically, and the entire input/output
measure has the actual time Jacobian. Retain all input labels
and original clock environment on reinstatement. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 2000000

theorem actualPhysicalJointHit_smul_input {n:ℕ}{D:Set (SpaceTime n)}(hD:IsOpen D)
    (μ:Measure ℝ)[SFinite μ](κ:Kernel ℝ (Spatial n))[IsMarkovKernel κ](c:ℝ≥0∞):
    actualPhysicalJointHit hD (c•μ) κ=c•actualPhysicalJointHit hD μ κ:=by
  unfold actualPhysicalJointHit
  rw [Measure.compProd_smul_left,Measure.compProd_smul_left,Measure.map_smul]
  exact (measurable_snd.prodMk measurable_fst.fst).aemeasurable

theorem actualPhysicalJointHit_congr_domain {n:ℕ}{D D':Set (SpaceTime n)}
    (hD:IsOpen D)(hD':IsOpen D')(hEq:D=D')
    (μ:Measure ℝ)(κ:Kernel ℝ (Spatial n)):
    actualPhysicalJointHit hD μ κ=actualPhysicalJointHit hD' μ κ:=by
  subst D'
  rfl

def renewalUnitOpenTime (w:RenewalPhase):Set ℝ:={t|renewalActualOpenAt t w}

theorem renewalUnitOpenTime_measurable (w:RenewalPhase):MeasurableSet (renewalUnitOpenTime w):=
  (measurable_id.prodMk measurable_const) renewalActualOpenAt_joint_measurable

/-- Literal normalization of newborn-open Lebesgue exposure. -/
theorem renewalFixedOpenTime_normalize {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1)):
    let d:=renewalYoungestLength B a n
    Measure.map (fun t:ℝ=>t/(d:ℝ)) (volume.restrict (renewalFixedOpenTime B a w))=
      (d:ℝ≥0∞)•volume.restrict (renewalUnitOpenTime (w (Fin.last n))):=by
  intro d
  let Q:ℝ→ℝ:=fun t=>t/(d:ℝ)
  let V:=renewalUnitOpenTime (w (Fin.last n))
  let U:=renewalFixedOpenTime B a w
  have hd:=renewalYoungestLength_pos hB ha n
  have hQ:Measurable Q:=measurable_id.div_const _
  have hV:=renewalUnitOpenTime_measurable (w (Fin.last n))
  have he:Q⁻¹'V=U:=by
    ext t
    unfold Q V U renewalUnitOpenTime renewalFixedOpenTime
    rw [renewalYoungestLength_coe hB ha n]
    rfl
  change Measure.map Q (volume.restrict U)=(d:ℝ≥0∞)•volume.restrict V
  rw [←he,←Measure.restrict_map hQ hV,actual_time_normalize_volume hd,
    Measure.restrict_smul]

/-- Literal normalized actual tail joint law, retaining the
entire active tail family. The Jacobian d multiplies the true
unit-gated transfer, not its conditional density twice. -/
theorem renewalFixedLiveTail_normalized {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(w:RenewalFamily (n+1)){m:ℕ}(hm:m≤n):
    let d:=renewalYoungestLength B a n
    let g:RenewalFamily (n-m+1):=fun j=>renewalTailClocks m w ⟨j.val,by have:=j.isLt;omega⟩
    let C':=renewalNormalizedCarrier d C
    let K':=actualScaledLocationKernel d (renewalFixedSpatialKernel K C x₀ w)
    Measure.map (actualScaledJointState d)
      (actualPhysicalJointHit (renewalTailDomain_open B a w hC m)
        (volume.restrict (renewalFixedOpenTime B a w)) (renewalFixedSpatialKernel K C x₀ w))=
      (d:ℝ≥0∞)•actualPhysicalJointHit
        (renewalTailDomain_open B ((B:ℝ≥0)^(n-m)) g (renewalNormalizedCarrier_closed d hC) 0)
        (volume.restrict (renewalUnitOpenTime (g (Fin.last (n-m))))) K':=by
  intro d g C' K'
  let D:=renewalTailDomain B a w C m
  let D':=renewalTailDomain B ((B:ℝ≥0)^(n-m)) g C' 0
  let hD:=renewalTailDomain_open B a w hC m
  let hD':=renewalTailDomain_open B ((B:ℝ≥0)^(n-m)) g (renewalNormalizedCarrier_closed d hC) 0
  let J:=renewalFixedSpatialKernel K C x₀ w
  letI:IsMarkovKernel J:=renewalFixedSpatialKernel_markov K hC.measurableSet x₀ w
  letI:IsMarkovKernel K':=by unfold K';change IsMarkovKernel (actualScaledLocationKernel d J);infer_instance
  have hd:=renewalYoungestLength_pos hB ha n
  have hLast:g (Fin.last (n-m))=w (Fin.last n):=by
    unfold g renewalTailClocks
    congr 1
    apply Fin.ext
    simp [renewalTailClockIndex]
    omega
  let μ:Measure ℝ:=volume.restrict (renewalFixedOpenTime B a w)
  let ν:Measure ℝ:=volume.restrict (renewalUnitOpenTime (w (Fin.last n)))
  let hΩ:=actualParabolicNormalizedDomain_open d hD
  letI:SFinite μ:=by unfold μ;infer_instance
  letI:SFinite ν:=by unfold ν;infer_instance
  change Measure.map (actualScaledJointState d) (actualPhysicalJointHit hD μ J)=
    (d:ℝ≥0∞)•actualPhysicalJointHit hD'
      (volume.restrict (renewalUnitOpenTime (g (Fin.last (n-m))))) K'
  have hEq:actualParabolicNormalizedDomain d D=D':=
    renewalTailDomain_youngest_normalization hB ha w C hm
  have hVol:Measure.map (fun t:ℝ=>t/(d:ℝ)) μ=(d:ℝ≥0∞)•ν:=
    renewalFixedOpenTime_normalize hB ha w
  calc
    _=actualPhysicalJointHit hΩ (Measure.map (fun t:ℝ=>t/(d:ℝ)) μ) K':=
      actualPhysicalJointHit_parabolic_scale hd hD μ J
    _=actualPhysicalJointHit hΩ ((d:ℝ≥0∞)•ν) K':=by rw [hVol]
    _=(d:ℝ≥0∞)•actualPhysicalJointHit hΩ ν K':=
      actualPhysicalJointHit_smul_input hΩ ν K' _
    _=_:=by
      rw [hLast]
      exact congrArg (fun P:Measure (SpaceTime 1×ℝ)=>(d:ℝ≥0∞)•P)
        (actualPhysicalJointHit_congr_domain hΩ hD' hEq ν K')

/-- For all nonnegative measurable tests, the inverse normalized
physical exit state/input time is mapped back exactly. This
restores arbitrary label functions and original clock-dependent
input weights under a common normalized operator. -/
theorem renewalFixedLiveTail_normalized_integral {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(w:RenewalFamily (n+1)){m:ℕ}(hm:m≤n)
    (H:SpaceTime 1×ℝ→ℝ≥0∞)(hH:Measurable H):
    let d:=renewalYoungestLength B a n
    let g:RenewalFamily (n-m+1):=fun j=>renewalTailClocks m w ⟨j.val,by have:=j.isLt;omega⟩
    let C':=renewalNormalizedCarrier d C
    let K':=actualScaledLocationKernel d (renewalFixedSpatialKernel K C x₀ w)
    (∫⁻v,H v∂actualPhysicalJointHit (renewalTailDomain_open B a w hC m)
        (volume.restrict (renewalFixedOpenTime B a w)) (renewalFixedSpatialKernel K C x₀ w))=
      (d:ℝ≥0∞)*∫⁻v,H (actualParabolicDenormalize d v.1,(d:ℝ)*v.2)
        ∂actualPhysicalJointHit (renewalTailDomain_open B ((B:ℝ≥0)^(n-m)) g
          (renewalNormalizedCarrier_closed d hC) 0)
          (volume.restrict (renewalUnitOpenTime (g (Fin.last (n-m))))) K':=by
  intro d g C' K'
  let P:=actualPhysicalJointHit (renewalTailDomain_open B a w hC m)
    (volume.restrict (renewalFixedOpenTime B a w)) (renewalFixedSpatialKernel K C x₀ w)
  let N:=actualScaledJointState (n:=1) d
  let U:SpaceTime 1×ℝ→SpaceTime 1×ℝ:=fun v=>(actualParabolicDenormalize d v.1,(d:ℝ)*v.2)
  have hd:=renewalYoungestLength_pos hB ha n
  have hdR:0<(d:ℝ):=hd
  have hU:Measurable U:=((actualParabolicDenormalize_continuous d).measurable.comp measurable_fst).prodMk
    (measurable_const.mul measurable_snd)
  have hN:Measurable N:=actualScaledJointState_measurable d
  have he:∀v,U (N v)=v:=by
    intro v
    apply Prod.ext
    · exact actualParabolicDenormalize_normalize hd v.1
    · change (d:ℝ)*(v.2/(d:ℝ))=v.2
      field_simp [hdR.ne']
  change (∫⁻v,H v∂P)=_
  calc
    _=(∫⁻v,(H∘U) (N v)∂P):=by simp [he]
    _=(∫⁻v,(H∘U) v∂Measure.map N P):=(lintegral_map (hH.comp hU) hN).symm
    _=_:=by
      unfold N P
      rw [renewalFixedLiveTail_normalized hB ha K hC x₀ w hm,lintegral_smul_measure,smul_eq_mul]
      rfl

end Caloric.Actual
