import Caloric.ActualRenewalIsolatedPhysicalIdentity

/-! For every nonnegative measurable output time/label test the
isolated comparison is precisely the sum over its two true
physical sibling endpoint hit kernels. Tests retain every
Borel time event including immediate closed-start mass. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 950000

theorem physicalSiblingPoint_distinct {d:ℝ≥0}(hd:0<d)(a:Spatial 1):
    physicalSiblingPoint d a false≠physicalSiblingPoint d a true:=by
  intro h
  have h' := congrArg (physicalSiblingNormalize d a ∘ fun x:Spatial 1=>(x,timeMake 0)) h
  change physicalSiblingNormalize d a (physicalSiblingPoint d a false,timeMake 0)=
    physicalSiblingNormalize d a (physicalSiblingPoint d a true,timeMake 0) at h'
  rw [physicalSiblingNormalize_point hd a false 0,physicalSiblingNormalize_point hd a true 0] at h'
  have he:=Prod.mk.inj h'
  exact pairPoint_distinct he.1

theorem actualPhysicalSiblingState_support {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(w:RenewalPhase)(i:Bool)(t:ℝ):
    ∀ᵐz∂physicalSiblingStateKernel hd a w i t,z.1∈physicalSiblingCarrier d a:=by
  let z:SpaceTime 1:=(physicalSiblingPoint d a i,timeMake t)
  have hC:IsClosed (physicalSiblingCarrier d a):=(isCompact_singleton.insert _).isClosed
  have h:=actualPhysicalHitKernel_spatial_support (physicalSiblingDomain_open hd a w) hC.measurableSet
    (fun y hy=>by change ¬(y.1∉physicalSiblingCarrier d a∨_) at hy;exact not_not.mp (not_or.mp hy).1)
    (Measure.dirac z)
  rw [Measure.dirac_bind (Kernel.measurable _) _] at h
  exact h

theorem actualNormalizedIsolatedOutput_physical_test {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d:ℝ≥0}(hd:0<d)(hD:Real.sqrt (d:ℝ)=ρ^k)
    (e:Fin (k+1)→Bool)(t:ℝ)(x:Spatial 1)(w:RenewalPhase)
    (H:ℝ×(Fin (k+1)→Bool)→ℝ≥0∞)(hH:Measurable H):
    let p:=actualWordParent e
    let i:=e (Fin.last k)
    let a:=actualCantorSiblingCenter ρ p
    (∫⁻v,H ((d:ℝ)*v.1,v.2)∂actualNormalizedIsolatedOutput ρ ((e,(t/(d:ℝ),x)),w))=
      (∫⁻z,physicalSiblingTest d a false (fun u=>H (u,actualCantorChild p false)) z∂physicalSiblingStateKernel hd a w i t)+
      ∫⁻z,physicalSiblingTest d a true (fun u=>H (u,actualCantorChild p true)) z∂physicalSiblingStateKernel hd a w i t:=by
  intro p i a
  let N:SpaceTime 1→ℝ×(Fin (k+1)→Bool):=fun z=>(timeValue z.2/(d:ℝ),actualSpatialLabel ρ ((√(d:ℝ))⁻¹•z.1))
  have hSm:Measurable (fun y:SpaceTime 1=>(√(d:ℝ))⁻¹•y.1):=
    (continuous_id.const_smul ((√(d:ℝ))⁻¹)).measurable.comp measurable_fst
  have hN:Measurable N:=((continuous_timeValue.measurable.comp measurable_snd).div_const _).prodMk
    ((actualSpatialLabel_measurable hρ hρ3).comp hSm)
  let V:ℝ×(Fin (k+1)→Bool)→ℝ≥0∞:=fun v=>H ((d:ℝ)*v.1,v.2)
  have hV:Measurable V:=hH.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  rw [←actualNormalizedIsolatedOutput_physical hρ hρ3 hd hD e t x w,lintegral_map hV hN]
  have hdR:0<(d:ℝ):=hd
  let F(b:Bool):SpaceTime 1→ℝ≥0∞:=physicalSiblingTest d a b (fun u=>H (u,actualCantorChild p b))
  have hF(b:Bool):Measurable (F b):=physicalSiblingTest_measurable d a b
    (hH.comp (measurable_id.prodMk measurable_const))
  change (∫⁻z,V (N z)∂physicalSiblingStateKernel hd a w i t)=
    (∫⁻z,F false z∂physicalSiblingStateKernel hd a w i t)+
      ∫⁻z,F true z∂physicalSiblingStateKernel hd a w i t
  rw [←lintegral_add_left (hF false)]
  have hLabel(b:Bool):actualSpatialLabel ρ ((√(d:ℝ))⁻¹•physicalSiblingPoint d a b)=actualCantorChild p b:=by
    rw [actualCantorPhysicalSibling_eq hD p b,actualNormalizedCantorRep_physical hρ (by simpa using hD)]
    exact actualNormalizedCantorRep_label hρ hρ3 _
  apply lintegral_congr_ae
  filter_upwards [actualPhysicalSiblingState_support hd a w i t] with z hz
  change z.1=physicalSiblingPoint d a false∨z.1=physicalSiblingPoint d a true at hz
  change H ((d:ℝ)*(timeValue z.2/(d:ℝ)),actualSpatialLabel ρ ((√(d:ℝ))⁻¹•z.1))=
    F false z+F true z
  rw [show (d:ℝ)*(timeValue z.2/(d:ℝ))=timeValue z.2 by field_simp [hdR.ne']]
  rcases hz with hz|hz
  · have hn:z.1≠physicalSiblingPoint d a true:=hz ▸ physicalSiblingPoint_distinct hd a
    simp [F,physicalSiblingTest,hz,hn,hLabel,physicalSiblingPoint_distinct hd a]
  · have hn:z.1≠physicalSiblingPoint d a false:=hz ▸ (physicalSiblingPoint_distinct hd a).symm
    simp [F,physicalSiblingTest,hz,hn,hLabel,(physicalSiblingPoint_distinct hd a).symm]

end Caloric.Actual
