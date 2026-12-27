import Caloric.ActualRenewalNormalizedLiveTail
import Caloric.ActualListJointTransport
import Caloric.ActualRenewalNormalizedInput

/-! Exact normalized primary L7 joint transport as integration of
its fixed-environment physical hit measures. This is the common
physical representation of the primary analytic and renewal
correction transports. No analytic estimate is invoked here.
Await verified primary ActualListJointTransport. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1200000

def listFixedLocation {n k:ℕ}(κ:Kernel (ListInput n k) (Spatial 1))
    (g:ClockOld n)(e:CantorLabel k):Kernel ℝ (Spatial 1):=
  κ.comap (fun t=>(g,t,e)) (measurable_const.prodMk (measurable_id.prodMk measurable_const))

instance {n k:ℕ}(κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    (g:ClockOld n)(e:CantorLabel k):IsMarkovKernel (listFixedLocation κ g e):=by
  unfold listFixedLocation
  infer_instance

def listFixedPhysicalOutput {n k:ℕ}(ρ:ℝ)(g:ClockOld n)(w:RenewalPhase)(e:CantorLabel k)
    (v:SpaceTime 1×ℝ):ListOutput n k×ListInput n k:=
  (((g,w),timeValue v.1.2,actualSpatialLabel ρ v.1.1),(g,v.2,e))

lemma listFixedPhysicalOutput_measurable {n k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (g:ClockOld n)(w:RenewalPhase)(e:CantorLabel k):
    Measurable (listFixedPhysicalOutput ρ g w e):=
  (measurable_const.prodMk ((continuous_timeValue.measurable.comp measurable_fst.snd).prodMk
    ((actualSpatialLabel_measurable hρ hρ3).comp measurable_fst.fst))).prodMk
  (measurable_const.prodMk (measurable_snd.prodMk measurable_const))

/-- Exact fixed-clock, fixed-label response to a true unit
window gate. This holds for arbitrary location kernel, without
any assumption of its spatial support. -/
theorem listFixedPhysicalJoint_integral {n k:ℕ}(B:ℕ){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    (g:ClockOld n)(w:RenewalPhase)(e:CantorLabel k)
    (H:ListOutput n k×ListInput n k→ℝ≥0∞)(hH:Measurable H):
    let C:=actualRescaledCantor ρ k
    let D:=actualListDomain C (normalizedListLength B (n+1)) (normalizedListOnset B (n+1))
      (listPhaseAssembly (g,w))
    let hD:=actualListDomain_open (actualRescaledCantor_compact (k:=k) hρ (by linarith)).isClosed
      (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) (listPhaseAssembly (g,w))
    (∫⁻v,H (listFixedPhysicalOutput ρ g w e v)
      ∂actualPhysicalJointHit hD (volume.restrict (renewalUnitOpenTime w)) (listFixedLocation κ g e))=
    ∫⁻t,∫⁻x,∫⁻p,if ((((g,t,e),w),x),p)∈listSampleLive B ρ then
       H (listSampleOutput B ρ ((((g,t,e),w),x),p),(g,t,e)) else 0
      ∂wienerMeasure 1∂κ (g,t,e)∂(volume:Measure ℝ):=by
  intro C D hD
  let F:=H∘listFixedPhysicalOutput ρ g w e
  have hF:Measurable F:=hH.comp (listFixedPhysicalOutput_measurable hρ hρ3 g w e)
  change (∫⁻v,F v∂actualPhysicalJointHit hD (volume.restrict (renewalUnitOpenTime w))
      (listFixedLocation κ g e))=_
  rw [actualPhysicalJointHit_lintegral hD _ _ F hF,
    ←lintegral_indicator (renewalUnitOpenTime_measurable w)]
  apply lintegral_congr
  intro t
  by_cases ht:t∈renewalUnitOpenTime w
  · rw [indicator_of_mem ht]
    change (∫⁻x,(∫⁻z,F (z,t)∂actualPhysicalHitKernel hD (x,timeMake t))∂κ (g,t,e))=_
    apply lintegral_congr
    intro x
    have hT:Measurable (fun z:SpaceTime 1=>F (z,t)):=hF.comp (measurable_id.prodMk measurable_const)
    rw [actualPhysicalHitKernel_test hD (x,timeMake t) _ hT]
    apply lintegral_congr
    intro p
    let v:ListInputSample n k:=((((g,t,e),w),x),p)
    have hOpen:renewalActualOpenAt (listSampleTime v) (listSampleEnvironment v).2:=ht
    change (if exitTime .forward D (x,timeMake t) p≠⊤ then
      F (actualPhysicalExitRecord D ((x,timeMake t),p),t) else 0)=
      if v∈listSampleLive B ρ then H (listSampleOutput B ρ v,(g,t,e)) else 0
    by_cases he:exitTime .forward D (x,timeMake t) p≠⊤
    · have hv:v∈listSampleLive B ρ:=⟨hOpen,he⟩
      rw [if_pos he,if_pos hv]
      unfold F listFixedPhysicalOutput listSampleOutput actualPhysicalExitRecord
        listSampleContact actualListContactPoint exitPoint listSampleExit actualListExitTime
        trajectory clockTime listSampleState listSampleTime listSamplePath listSampleEnvironment
      simp only [timeValue_make,ENNReal.coe_toNNReal_eq_toReal]
      rfl
    · have hv:v∉listSampleLive B ρ:=fun h=>he h.2
      rw [if_neg he,if_neg hv]
  · rw [indicator_of_notMem ht]
    have hv(x:Spatial 1)(p:SpatialPath 1):((((g,t,e),w),x),p)∉listSampleLive B ρ:=
      fun h=>ht h.1
    simp_rw [if_neg (hv _ _),lintegral_zero]

/-- Full analytic normalized L7 joint measure, integrated over
true old clocks, true independent newest clock, and all actual
input labels. Fixed physical kernels are exactly the same ones
as in renewalFixedLiveTail_normalized. -/
theorem actualListJointTransport_fixedPhysical_integral {n k:ℕ}(B:ℕ){ρ:ℝ}
    (hρ:0<ρ)(hρ3:ρ≤1/3)(κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    (H:ListOutput n k×ListInput n k→ℝ≥0∞)(hH:Measurable H):
    let C:=actualRescaledCantor ρ k
    (∫⁻v,H v∂actualListJointTransport B ρ κ)=
      ∫⁻g,∫⁻w,∫⁻e,∫⁻v,H (listFixedPhysicalOutput ρ g w e v)
        ∂actualPhysicalJointHit
          (actualListDomain_open (actualRescaledCantor_compact (k:=k) hρ (by linarith)).isClosed
            (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) (listPhaseAssembly (g,w)))
          (volume.restrict (renewalUnitOpenTime w)) (listFixedLocation κ g e)
        ∂(Measure.count:Measure (CantorLabel k))∂renewalClockMeasure∂oldClockMeasure n:=by
  intro C
  let A:=listSampleLive (n:=n) (k:=k) B ρ
  let Q:ListInputSample n k→ℝ≥0∞:=fun v=>
    if v∈A then H (listSampleOutput B ρ v,listSampleInput v) else 0
  have hQ:Measurable Q:=Measurable.ite (listSampleLive_measurable B hρ (by linarith))
    (hH.comp ((listSampleOutput_measurable B hρ hρ3).prodMk listSampleInput_measurable)) measurable_const
  let Q₁:(ListInput n k×RenewalPhase)×Spatial 1→ℝ≥0∞:=
    fun v=>∫⁻p,Q (v,p)∂wienerMeasure 1
  have hQ₁:Measurable Q₁:=hQ.lintegral_prod_right'
  let G:ListInput n k×RenewalPhase→ℝ≥0∞:=fun v=>∫⁻x,Q₁ (v,x)∂liftedLocationKernel κ v
  have hG:Measurable G:=hQ₁.lintegral_kernel_prod_right'
  have hInt:=actualListJointTransport_integral B hρ hρ3 κ hH
  change (∫⁻v,H v∂actualListJointTransport B ρ κ)=
    ∫⁻g,∫⁻w,∫⁻e,∫⁻v,H (listFixedPhysicalOutput ρ g w e v)∂actualPhysicalJointHit _ _ _
      ∂(Measure.count:Measure (CantorLabel k))∂renewalClockMeasure∂oldClockMeasure n
  rw [hInt]
  change (∫⁻i,∫⁻w,G (i,w)∂renewalClockMeasure∂listInputReference n k)=_
  rw [listInputReference]
  have hOuter:Measurable (fun i:ListInput n k=>∫⁻w,G (i,w)∂renewalClockMeasure):=
    hG.lintegral_prod_right'
  rw [lintegral_prod _ hOuter.aemeasurable]
  apply lintegral_congr
  intro g
  let F:(ℝ×CantorLabel k)×RenewalPhase→ℝ≥0∞:=fun v=>G ((g,v.1),v.2)
  have hF:Measurable F:=hG.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  change (∫⁻i,∫⁻w,F (i,w)∂renewalClockMeasure∂(volume:Measure ℝ).prod Measure.count)=_
  rw [lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr
  intro w
  have hW:Measurable (fun i:ℝ×CantorLabel k=>F (i,w)):=hF.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_prod_symm' _ hW]
  apply lintegral_congr
  intro e
  exact (listFixedPhysicalJoint_integral B hρ hρ3 κ g w e H hH).symm

end Caloric.Actual
