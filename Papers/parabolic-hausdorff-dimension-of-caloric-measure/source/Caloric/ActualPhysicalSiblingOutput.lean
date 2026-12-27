import Caloric.ActualPhysicalSiblingScale
import Caloric.ActualPhysicalJointScale
import Caloric.ActualPairFamilySection
import Caloric.ActualPairFamilySectionIntegrand

/-! Weighted actual physical pair exit, including identity on
closed starts. The scale-transfer identity uses exact normalized
first-hit kernels and true label membership; hence the L6 family
estimate applies after genuine physical rescaling without an
extra factor or any assumed law of the conditional hit time. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 900000

def physicalSiblingStateKernel {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(w:RenewalPhase)(origin:Bool):
    Kernel ℝ (SpaceTime 1):=
  (actualPhysicalHitKernel (physicalSiblingDomain_open hd a w)).comap
    (fun t=>(physicalSiblingPoint d a origin,timeMake t))
    (measurable_const.prodMk continuous_timeMake.measurable)

instance {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(w:RenewalPhase)(origin:Bool):
    IsFiniteKernel (physicalSiblingStateKernel hd a w origin):=by
  unfold physicalSiblingStateKernel
  infer_instance

def physicalSiblingOutput {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(w:RenewalPhase)
    (origin dest:Bool)(f:ℝ→ℝ≥0∞):Measure ℝ:=
  Measure.map (fun v:ℝ×SpaceTime 1=>timeValue v.2.2)
    (((volume:Measure ℝ).withDensity f ⊗ₘ physicalSiblingStateKernel hd a w origin).restrict
      {v|v.2.1=physicalSiblingPoint d a dest})

def physicalSiblingTest (d:ℝ≥0)(a:Spatial 1)(dest:Bool)(H:ℝ→ℝ≥0∞)(z:SpaceTime 1):ℝ≥0∞:=
  if z.1=physicalSiblingPoint d a dest then H (timeValue z.2) else 0

theorem physicalSiblingTest_measurable (d:ℝ≥0)(a:Spatial 1)(dest:Bool)
    {H:ℝ→ℝ≥0∞}(hH:Measurable H):Measurable (physicalSiblingTest d a dest H):=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (hH.comp (continuous_timeValue.measurable.comp measurable_snd)) measurable_const

theorem physicalSiblingOutput_test {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(w:RenewalPhase)
    (origin dest:Bool){f:ℝ→ℝ≥0∞}(hf:Measurable f){H:ℝ→ℝ≥0∞}(hH:Measurable H):
    (∫⁻t,H t∂physicalSiblingOutput hd a w origin dest f)=
      ∫⁻s,f s*(∫⁻z,physicalSiblingTest d a dest H z∂physicalSiblingStateKernel hd a w origin s):=by
  let A:Set (ℝ×SpaceTime 1):={v|v.2.1=physicalSiblingPoint d a dest}
  have hA:MeasurableSet A:=measurableSet_eq_fun measurable_snd.fst measurable_const
  let G:ℝ×SpaceTime 1→ℝ:=fun v=>timeValue v.2.2
  have hG:Measurable G:=continuous_timeValue.measurable.comp measurable_snd.snd
  unfold physicalSiblingOutput
  change (∫⁻t,H t∂Measure.map G
    (((volume:Measure ℝ).withDensity f⊗ₘphysicalSiblingStateKernel hd a w origin).restrict A))=_
  rw [lintegral_map hH hG,←lintegral_indicator hA]
  let F:ℝ×SpaceTime 1→ℝ≥0∞:=fun v=>physicalSiblingTest d a dest H v.2
  have hF:Measurable F:=(physicalSiblingTest_measurable d a dest hH).comp measurable_snd
  have he:A.indicator (fun v:ℝ×SpaceTime 1=>H (G v))=F:=by
    funext v
    simp [F,A,G,Set.indicator_apply,physicalSiblingTest]
  change (∫⁻v,A.indicator (fun v=>H (G v)) v∂_) = _
  rw [he,Measure.lintegral_compProd hF]
  let L:ℝ→ℝ≥0∞:=fun s=>∫⁻z,F (s,z)∂physicalSiblingStateKernel hd a w origin s
  have hL:Measurable L:=((physicalSiblingTest_measurable d a dest hH).comp measurable_snd :
    Measurable F).lintegral_kernel_prod_right'
  change (∫⁻s,L s∂volume.withDensity f)=_
  exact lintegral_withDensity_eq_lintegral_mul _ hf hL

def unitPairExitTest (dest:Bool)(H:ℝ→ℝ≥0∞)(z:SpaceTime 1):ℝ≥0∞:=
  if z.1=pairPoint dest then H (timeValue z.2) else 0

theorem unitPairExitTest_measurable (dest:Bool){H:ℝ→ℝ≥0∞}(hH:Measurable H):
    Measurable (unitPairExitTest dest H):=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (hH.comp (continuous_timeValue.measurable.comp measurable_snd)) measurable_const

theorem physicalSiblingTest_normalize {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(dest:Bool)
    (H:ℝ→ℝ≥0∞)(z:SpaceTime 1):
    physicalSiblingTest d a dest (fun t=>H (t/(d:ℝ))) z=
      unitPairExitTest dest H (physicalSiblingNormalize d a z):=by
  have hs:√(d:ℝ)≠0:=(sqrt_pos.2 (show 0<(d:ℝ) from hd)).ne'
  have he:z.1=physicalSiblingPoint d a dest↔(physicalSiblingNormalize d a z).1=pairPoint dest:=by
    unfold physicalSiblingPoint physicalSiblingNormalize actualParabolicNormalize actualSpatialTranslate
    constructor
    · intro h
      rw [h]
      change (√(d:ℝ))⁻¹•(√(d:ℝ)•pairPoint dest+a+ -a)=pairPoint dest
      rw [add_neg_cancel_right,smul_smul,inv_mul_cancel₀ hs,one_smul]
    · intro h
      change (√(d:ℝ))⁻¹•(z.1+ -a)=pairPoint dest at h
      have h' :=congrArg (fun y:Spatial 1=>√(d:ℝ)•y) h
      rw [smul_smul,mul_inv_cancel₀ hs,one_smul] at h'
      simpa only [add_assoc,neg_add_cancel,add_zero] using congrArg (fun y:Spatial 1=>y+a) h'
  have ht:timeValue (physicalSiblingNormalize d a z).2=timeValue z.2/(d:ℝ):=by
    unfold physicalSiblingNormalize actualParabolicNormalize actualSpatialTranslate
    rw [timeValue_make]
  by_cases hz:z.1=physicalSiblingPoint d a dest
  · simp [physicalSiblingTest,unitPairExitTest,hz,he.mp hz,ht]
  · have hn:¬(physicalSiblingNormalize d a z).1=pairPoint dest:=fun hh=>hz (he.mpr hh)
    simp [physicalSiblingTest,unitPairExitTest,hz,hn]

theorem physicalSiblingTest_kernel_normalize {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(w:RenewalPhase)
    (origin dest:Bool){H:ℝ→ℝ≥0∞}(hH:Measurable H)(s:ℝ):
    (∫⁻z,physicalSiblingTest d a dest (fun t=>H (t/(d:ℝ))) z
        ∂physicalSiblingStateKernel hd a w origin s)=
      ∫⁻z,unitPairExitTest dest H z∂actualPhysicalHitKernel
        (renewalAcceptedDomain_open physicalPair_closed w) (pairPoint origin,timeMake (s/(d:ℝ))):=by
  simp_rw [physicalSiblingTest_normalize hd a dest H]
  have hN:Measurable (physicalSiblingNormalize d a):=(physicalSiblingNormalize_continuous d a).measurable
  have hJ:Measurable (unitPairExitTest dest H):=unitPairExitTest_measurable dest hH
  change (∫⁻z,unitPairExitTest dest H (physicalSiblingNormalize d a z)∂
    actualPhysicalHitKernel (physicalSiblingDomain_open hd a w)
      (physicalSiblingPoint d a origin,timeMake s))=_
  calc
    _=∫⁻z,unitPairExitTest dest H z∂Measure.map (physicalSiblingNormalize d a)
      (actualPhysicalHitKernel (physicalSiblingDomain_open hd a w)
      (physicalSiblingPoint d a origin,timeMake s)):=(lintegral_map hJ hN).symm
    _=_:=by rw [physicalSiblingKernel_scale hd a w,physicalSiblingNormalize_point hd a origin s]

theorem unitPairExitTest_kernel (w:RenewalPhase)(origin dest:Bool){H:ℝ→ℝ≥0∞}(hH:Measurable H)(s:ℝ):
    (∫⁻z,unitPairExitTest dest H z∂actualPhysicalHitKernel
        (renewalAcceptedDomain_open physicalPair_closed w) (pairPoint origin,timeMake s))=
      ∫⁻p,if (s,p)∈pairRunEvent origin dest w then H (pairRunRecord origin w (s,p)).1 else 0
        ∂wienerMeasure 1:=by
  rw [actualPhysicalHitKernel_test _ _ _ (unitPairExitTest_measurable dest hH)]
  apply lintegral_congr
  intro p
  unfold pairRunEvent pairRunDuration pairRunRecord pairRun renewalAcceptedRunTime renewalAcceptedRecord
    actualPhysicalExitRecord renewalStateST unitPairExitTest
  simp only [mem_setOf_eq,renewalAcceptedRunTime,renewalStateST]
  split_ifs <;> simp_all

end Caloric.Actual
