import Caloric.ActualPhysicalSiblingOutput

/-! Exact scaled actual isolated sibling output measure. The old
data are not needed for this fixed-phase identity; the verified
family Borel output density can then be invoked after defining the
joint normalized incoming d f(d·), for each old clock and label. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

def unitWeightInput (f:ℝ→ℝ≥0∞)(d:ℝ≥0)(v:Unit×ℝ):ℝ≥0∞:=
  (d:ℝ≥0∞)*f ((d:ℝ)*v.2)

theorem unitWeightInput_measurable {f:ℝ→ℝ≥0∞}(hf:Measurable f)(d:ℝ≥0):
    Measurable (unitWeightInput f d):=
  measurable_const.mul (hf.comp (measurable_const.mul measurable_snd))

theorem physicalSiblingOutput_scale {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(w:RenewalPhase)
    (origin dest:Bool){f:ℝ→ℝ≥0∞}(hf:Measurable f):
    Measure.map (fun s:ℝ=>s/(d:ℝ)) (physicalSiblingOutput hd a w origin dest f)=
      pairFamilyConditional origin dest (unitWeightInput f d) ((),w):=by
  let T:ℝ→ℝ:=fun t=>t/(d:ℝ)
  have hT:Measurable T:=measurable_id.div_const _
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_map hH hT]
  change (∫⁻t,(H∘T) t∂physicalSiblingOutput hd a w origin dest f)=_
  rw [physicalSiblingOutput_test hd a w origin dest hf (hH.comp hT)]
  let K:Kernel ℝ (SpaceTime 1):=(actualPhysicalHitKernel (renewalAcceptedDomain_open physicalPair_closed w)).comap
    (fun t=>(pairPoint origin,timeMake t)) (measurable_const.prodMk continuous_timeMake.measurable)
  let J:ℝ→ℝ≥0∞:=fun u=>∫⁻z,unitPairExitTest dest H z∂K u
  have hJ:Measurable J:=((unitPairExitTest_measurable dest hH).comp
    (measurable_snd:Measurable (Prod.snd:ℝ×SpaceTime 1→SpaceTime 1))).lintegral_kernel_prod_right'
  have he(s:ℝ):(∫⁻z,physicalSiblingTest d a dest (H∘T) z∂physicalSiblingStateKernel hd a w origin s)=J (T s):=
    physicalSiblingTest_kernel_normalize hd a w origin dest hH s
  simp_rw [he]
  change (∫⁻s,(f*(J∘T)) s∂volume)=_
  rw [←lintegral_withDensity_eq_lintegral_mul _ hf (hJ.comp hT)]
  change (∫⁻s,J (T s)∂volume.withDensity f)=_
  rw [←lintegral_map hJ hT]
  change (∫⁻u,J u∂Measure.map (fun s:ℝ=>s/(d:ℝ)) (volume.withDensity f))=_
  rw [actual_time_normalize_density hd f hf]
  have hF:Measurable (fun u:ℝ=>(d:ℝ≥0∞)*f ((d:ℝ)*u)):=measurable_const.mul
    (hf.comp (measurable_const.mul measurable_id))
  rw [lintegral_withDensity_eq_lintegral_mul _ hF hJ,
    pairFamilyConditional_test origin dest (unitWeightInput_measurable hf d) ((),w) hH]
  apply lintegral_congr
  intro u
  change ((d:ℝ≥0∞)*f ((d:ℝ)*u))*J u=_
  have hJt:J u=∫⁻p,if (u,p)∈pairRunEvent origin dest w then H (pairRunRecord origin w (u,p)).1 else 0
      ∂wienerMeasure 1:=unitPairExitTest_kernel w origin dest hH u
  rw [hJt]
  let C:ℝ≥0∞:=(d:ℝ≥0∞)*f ((d:ℝ)*u)
  let F:SpatialPath 1→ℝ≥0∞:=fun p=>if (u,p)∈pairRunEvent origin dest w then
    H (pairRunRecord origin w (u,p)).1 else 0
  have hF:Measurable F:=Measurable.ite
    ((measurable_const.prodMk measurable_id:Measurable (fun p:SpatialPath 1=>(u,p)))
      (pairRunEvent_measurable origin dest w))
    (hH.comp ((pairRunRecord_fixed_measurable origin w).fst.comp
      (measurable_const.prodMk measurable_id))) measurable_const
  change C*(∫⁻p,F p∂wienerMeasure 1)=_
  rw [←lintegral_const_mul _ hF]
  apply lintegral_congr
  intro p
  change C*F p=if (u,p)∈pairRunEvent origin dest w then C*H (pairRunRecord origin w (u,p)).1 else 0
  by_cases hp:(u,p)∈pairRunEvent origin dest w <;> simp [F,hp]

end Caloric.Actual
