import R324.ActualCircularEnergyDef
import R324.ActualFourierFunctionClass
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2500000

/-- Tonelli + actual Fourier squared identity, for continuous angular
averages of translates, at every real radius and all Schwartz input. -/
theorem actual_circular_energy_parseval_class {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(R:ℝ):
    (∫⁻x,spatialCircularEnergy K R f x)=∫⁻ξ,frequencyCircularEnergy K R ξ*ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  let A:Plane×ℝ→ℝ≥0∞:=fun p=>radialEnergyWeight p.2*ENNReal.ofReal (‖circularConvolution K (R*p.2) f p.1‖^2)
  let B:Plane×ℝ→ℝ≥0∞:=fun p=>radialEnergyWeight p.2*ENNReal.ofReal (‖circularSymbol K (R*p.2) p.1‖^2)
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2)
  have hM:Measurable (fun p:Plane×ℝ=>(R*p.2,p.1)):=(measurable_const.mul measurable_snd).prodMk measurable_fst
  have hmA:Measurable A:=(radialEnergyWeight_measurable.comp measurable_snd).mul
    (((circularConvolution_joint_measurable hmK hf.continuous.measurable).comp hM).norm.pow_const 2 |>.ennreal_ofReal)
  have hmB:Measurable B:=(radialEnergyWeight_measurable.comp measurable_snd).mul
    (((circularSymbol_joint_measurable hmK).comp hM).norm.pow_const 2 |>.ennreal_ofReal)
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  have hmBF:Measurable (fun p:Plane×ℝ=>B p*F p.1):=hmB.mul (hmF.comp measurable_fst)
  have hL:(∫⁻x,spatialCircularEnergy K R f x)=∫⁻t,∫⁻x,A (x,t) ∂volume ∂η:=by
    change (∫⁻x,∫⁻t,A (x,t) ∂η ∂volume)=_
    rw [←lintegral_prod _ hmA.aemeasurable,lintegral_prod_symm _ hmA.aemeasurable]
  have hR:(∫⁻ξ,frequencyCircularEnergy K R ξ*F ξ)=∫⁻t,∫⁻ξ,B (ξ,t)*F ξ ∂volume ∂η:=by
    change (∫⁻ξ,(∫⁻t,B (ξ,t) ∂η)*F ξ)=_
    have he:∀ξ:Plane,(∫⁻t,B (ξ,t) ∂η)*F ξ=∫⁻t,B (ξ,t)*F ξ ∂η:=by
      intro ξ
      exact (lintegral_mul_const _ (hmB.comp (measurable_const.prodMk measurable_id))).symm
    simp_rw [he]
    rw [←lintegral_prod _ hmBF.aemeasurable,lintegral_prod_symm _ hmBF.aemeasurable]
  rw [hL,hR]
  apply lintegral_congr
  intro t
  have hClass:FourierFunctionClass (circularConvolution K (R*t) f):=hf.shift circleProb hmK hK (circularShift_measurable _)
  have hEq:=fourierFunction_parseval hClass
  simp_rw [show ∀ξ,𝓕 (circularConvolution K (R*t) f) ξ=circularSymbol K (R*t) ξ*𝓕 f ξ by
    intro ξ;exact actual_shiftConvolution_fourier circleProb hmK hK (circularShift_measurable _) hf.continuous.measurable hf.integrable ξ,norm_mul,mul_pow] at hEq
  have hSym:Measurable (circularSymbol K (R*t)):=shiftMultiplier_measurable circleProb hmK (circularShift_measurable _)
  have hC:Measurable (circularConvolution K (R*t) f):=
    ((circularConvolution_joint_measurable hmK hf.continuous.measurable).comp (measurable_const.prodMk measurable_id))
  have hFm:Measurable (fun ξ:Plane=>‖𝓕 (f:Plane→ℂ) ξ‖^2):=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2
  have hProd:Measurable (fun ξ:Plane=>ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2)):=
    ((hSym.norm.pow_const 2).mul hFm).ennreal_ofReal
  have hAlin:(∫⁻x,A (x,t) ∂volume)=radialEnergyWeight t*(∫⁻x,ENNReal.ofReal (‖circularConvolution K (R*t) f x‖^2)):=by
    change (∫⁻x:Plane,radialEnergyWeight t*ENNReal.ofReal (‖circularConvolution K (R*t) f x‖^2) ∂(volume:Measure Plane))=_
    exact lintegral_const_mul (μ:=volume) (radialEnergyWeight t) (hC.norm.pow_const 2 |>.ennreal_ofReal)
  have hBlin:(∫⁻ξ,B (ξ,t)*F ξ ∂volume)=radialEnergyWeight t*(∫⁻ξ,ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2)):=by
    have hEqPoint:∀ξ:Plane,B (ξ,t)*F ξ=radialEnergyWeight t*ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
      intro ξ
      unfold B F
      rw [ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
    simp_rw [hEqPoint]
    exact lintegral_const_mul (μ:=volume) (radialEnergyWeight t) hProd
  rw [hAlin,hBlin,hEq]
end
end R324
