import R324.ActualCircleRotation
import Mathlib.Analysis.Fourier.AddCircle
namespace R324
open MeasureTheory Set Metric Filter Real TopologicalSpace
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2100000
local instance periodPositive : Fact (0<2*π):=⟨by positivity⟩

lemma circleHaar_eq_addCircle_map:
    Measure.map (AddCircle.toCircle (T:=2*π)) (@AddCircle.haarAddCircle (2*π) _)=circleProb:=by
  let F:AddCircle (2*π)→Circle:=AddCircle.toCircle
  let μ:Measure (AddCircle (2*π)):=AddCircle.haarAddCircle
  let ν:Measure Circle:=Measure.map F μ
  have hm:Measurable F:=AddCircle.continuous_toCircle.measurable
  haveI:IsProbabilityMeasure ν:=isProbabilityMeasure_map hm.aemeasurable
  haveI:Measure.IsMulLeftInvariant ν:=by
    constructor
    intro g
    obtain ⟨s,hs⟩:∃s:AddCircle (2*π),F s=g:=by
      use (AddCircle.homeomorphCircle (by positivity:2*π≠0)).symm g
      unfold F
      rw [←AddCircle.homeomorphCircle_apply (by positivity:2*π≠0)]
      exact Homeomorph.apply_symm_apply _ _
    have he:(fun t:AddCircle (2*π)=>g*F t)=F∘(fun t:AddCircle (2*π)=>s+t):=by
      funext t
      change g*F t=F (s+t)
      rw [←hs,show F (s+t)=F s*F t from AddCircle.toCircle_add _ _]
    change Measure.map (fun x:Circle=>g*x) (Measure.map F μ)=Measure.map F μ
    have hmul:Measurable (fun x:Circle=>g*x):=measurable_id.const_mul g
    have hadd:Measurable (fun t:AddCircle (2*π)=>s+t):=measurable_id.const_add s
    rw [Measure.map_map hmul hm]
    change Measure.map (fun t:AddCircle (2*π)=>g*F t) μ=_
    rw [he,←Measure.map_map hm hadd,map_add_left_eq_self]
  exact ((Measure.haarMeasure_eq_iff (⊤:PositiveCompacts Circle) ν).mpr (by rw [PositiveCompacts.coe_top];exact measure_univ)).symm

/-- Explicit true angular density for normalized multiplicative Haar.
No assumed polar-coordinate law is needed. -/
theorem circleHaar_exp_interval:
    Measure.map (fun t:ℝ=>Circle.exp t) ((ENNReal.ofReal (2*π))⁻¹ •
      (volume.restrict (Ioc (-π) π))) = circleProb:=by
  have hP:=AddCircle.measurePreserving_mk (2*π) (-π)
  have hI:Ioc (-π) (-π+2*π)=Ioc (-π) π:=by congr 1;ring
  rw [hI] at hP
  have hM:(Measure.map (fun t:ℝ=>(t:AddCircle (2*π))) (volume.restrict (Ioc (-π) π)))=
       ENNReal.ofReal (2*π) • (@AddCircle.haarAddCircle (2*π) _):=
    hP.map_eq.trans AddCircle.volume_eq_smul_haarAddCircle
  have he:(fun t:ℝ=>Circle.exp t)=AddCircle.toCircle (T:=2*π)∘(fun t:ℝ=>(t:AddCircle (2*π))):=by
    funext t
    rw [Function.comp_apply,AddCircle.toCircle_apply_mk,div_self (by positivity:2*π≠0),one_mul]
  rw [he,←Measure.map_map AddCircle.continuous_toCircle.measurable AddCircle.measurable_mk',
    Measure.map_smul,hM,smul_smul,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_smul,
    circleHaar_eq_addCircle_map]
end
end R324
