import Caloric.ActualPhysicalPairFamilyEnergy
import Caloric.ActualPhysicalSiblingOutputScale
import Caloric.ActualPairFamilyPhase

/-! Exact a.e. physical conditional output law for arbitrary
retained earlier data/parent label, with a genuine center allowed
to vary with that data. This concludes the physical L6 bridge
from the verified normalized pair before adding L8 and L9. 
The normalization and a.e. phase law are still source-only
dependencies; no assertion of compiled completion yet. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 950000
variable {W:Type*}[MeasurableSpace W]

theorem actual_time_denormalize_density {d:ℝ≥0}(hd:0<d)
    {f:ℝ→ℝ≥0∞}(hf:Measurable f):
    Measure.map (fun t:ℝ=>(d:ℝ)*t) (volume.withDensity f)=
      volume.withDensity (fun s=>(d:ℝ≥0∞)⁻¹*f (s/(d:ℝ))):=by
  have hD:0<(d:ℝ):=hd
  have h:=actual_time_normalize_density (d:=d⁻¹) (inv_pos.2 hd) f hf
  rw [ENNReal.coe_inv hd.ne'] at h
  simpa only [NNReal.coe_inv,div_eq_mul_inv,inv_inv,mul_comm] using h

theorem actualFamilyTimeNormalize_mass (d:ℝ≥0)(hd:0<d)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f)(w:W):
    (∫⁻u,actualFamilyTimeNormalize d f (w,u)∂volume)=∫⁻s,f (w,s)∂volume:=by
  let F:ℝ→ℝ≥0∞:=fun s=>f (w,s)
  have hF:Measurable F:=hf.comp (measurable_const.prodMk measurable_id)
  have h:=actual_time_normalize_energy hd F hF (p:=1) le_rfl
  change (∫⁻u,(actualFamilyTimeNormalize d f (w,u))^1∂volume)=_ at h
  simpa only [ENNReal.rpow_one,sub_self,ENNReal.rpow_zero,one_mul] using h

theorem physicalSiblingOutput_family_scale {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(w:W)
    (v:RenewalPhase)(origin dest:Bool){f:W×ℝ→ℝ≥0∞}(hf:Measurable f):
    Measure.map (fun s:ℝ=>s/(d:ℝ)) (physicalSiblingOutput hd a v origin dest (fun s=>f (w,s)))=
      pairFamilyConditional origin dest (actualFamilyTimeNormalize d f) (w,v):=by
  have hf':Measurable (fun s:ℝ=>f (w,s)):=hf.comp (measurable_const.prodMk measurable_id)
  have h:=physicalSiblingOutput_scale hd a v origin dest hf'
  change _=pairFamilyConditional origin dest (actualFamilyTimeNormalize d f) (w,v)
  exact h

theorem physicalSiblingSplit_family_conditional
    (μ:Measure W)[SigmaFinite μ]{d:ℝ≥0}(hd:0<d)(a:W→Spatial 1)(side:Bool)
    {f g:W×ℝ→ℝ≥0∞}(hf:Measurable f)(hg:Measurable g)
    (hfMass:∀ᵐw∂μ,(∫⁻s,f (w,s)∂volume)≠⊤)
    (hgMass:∀ᵐw∂μ,(∫⁻s,g (w,s)∂volume)≠⊤):
    ∀ᵐz∂μ.prod renewalClockMeasure,
      physicalSiblingOutput hd (a z.1) z.2 false side (fun s=>f (z.1,s))+
      physicalSiblingOutput hd (a z.1) z.2 true side (fun s=>g (z.1,s))=
        volume.withDensity (fun t=>physicalPairFamilyDensity d side f g (z.1,(z.2,t))):=by
  let F:=actualFamilyTimeNormalize d f
  let G:=actualFamilyTimeNormalize d g
  have hF:Measurable F:=actualFamilyTimeNormalize_measurable d hf
  have hG:Measurable G:=actualFamilyTimeNormalize_measurable d hg
  have hFm:∀ᵐw∂μ,(∫⁻s,F (w,s)∂volume)≠⊤:=
    hfMass.mono (fun w hw=>by simpa only [F,actualFamilyTimeNormalize_mass d hd hf] using hw)
  have hGm:∀ᵐw∂μ,(∫⁻s,G (w,s)∂volume)≠⊤:=
    hgMass.mono (fun w hw=>by simpa only [G,actualFamilyTimeNormalize_mass d hd hg] using hw)
  have hh:=pairFamilySplit_conditional_eq μ side hF hG hFm hGm
  filter_upwards [hh] with z hz
  let R:=physicalSiblingOutput hd (a z.1) z.2 false side (fun s=>f (z.1,s))+
      physicalSiblingOutput hd (a z.1) z.2 true side (fun s=>g (z.1,s))
  let T:ℝ→ℝ:=fun s=>s/(d:ℝ)
  let U:ℝ→ℝ:=fun u=>(d:ℝ)*u
  have hT:Measurable T:=measurable_id.div_const _
  have hU:Measurable U:=measurable_const.mul measurable_id
  let P:ℝ→ℝ≥0∞:=fun t=>pairFamilySplitDensity side F G (z.1,(z.2,t))
  have hP:Measurable P:=(pairFamilySplitDensity_measurable side hF hG).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmap:Measure.map T R=volume.withDensity P:=by
    unfold R
    rw [Measure.map_add _ _ hT,physicalSiblingOutput_family_scale hd (a z.1) z.1 z.2 false side hf,
      physicalSiblingOutput_family_scale hd (a z.1) z.1 z.2 true side hg]
    exact hz
  have hUT:U∘T=id:=by
    funext x
    change (d:ℝ)*(x/(d:ℝ))=x
    have hdR:0<(d:ℝ):=hd
    field_simp [hdR.ne']
  change R=_
  calc
    R=Measure.map U (Measure.map T R):=by rw [Measure.map_map hU hT,hUT,Measure.map_id]
    _=Measure.map U (volume.withDensity P):=congrArg (Measure.map U) hmap
    _=volume.withDensity (fun t=>(d:ℝ≥0∞)⁻¹*P (t/(d:ℝ))):=actual_time_denormalize_density hd hP
    _=_:=by
      congr 1
      funext t
      change (d:ℝ≥0∞)⁻¹*P (t/(d:ℝ))=
        (↑(d⁻¹:ℝ≥0):ℝ≥0∞)*P ((↑(d⁻¹:ℝ≥0):ℝ)*t)
      rw [ENNReal.coe_inv hd.ne',NNReal.coe_inv,div_eq_mul_inv,mul_comm (d:ℝ)⁻¹ t]

end Caloric.Actual
