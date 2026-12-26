import R324.ActualFourierFunctionClass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- Genuine pointwise recovery by Fourier inversion and dominated
convergence; all functions belong to actual Fourier-L1 class. -/
theorem actual_fourier_dominated_pointwise_limit
    (g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hg:∀n,FourierFunctionClass (g n))(hf:FourierFunctionClass f)
    (bound:Plane→ℝ)(hI:Integrable bound)(hB:∀n ξ,‖𝓕 (g n) ξ‖≤bound ξ)
    (hLim:∀ξ,Tendsto (fun n=>𝓕 (g n) ξ) atTop (𝓝 (𝓕 f ξ)))(x:Plane):
    Tendsto (fun n=>g n x) atTop (𝓝 (f x)):=by
  let c:Plane→ℂ:=fun ξ=>Complex.exp ((↑(2*π*⟪ξ,x⟫)*Complex.I))
  have hc:Continuous c:=by unfold c;fun_prop
  have hc1:∀ξ,‖c ξ‖=1:=by intro ξ;unfold c;rw [Complex.norm_exp];simp
  have hme:∀n,Measurable (fun ξ=>c ξ*𝓕 (g n) ξ):=fun n=>
    hc.measurable.mul (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner (hg n).integrable).measurable
  have h:=tendsto_integral_of_dominated_convergence (μ:=volume) (F:=fun n ξ=>c ξ*𝓕 (g n) ξ)
    (f:=fun ξ=>c ξ*𝓕 f ξ) bound (fun n=>(hme n).aestronglyMeasurable) hI
    (fun n=>Eventually.of_forall fun ξ=>by rw [norm_mul,hc1,one_mul];exact hB n ξ)
    (Eventually.of_forall fun ξ=>(hLim ξ).const_mul (c ξ))
  have he:∀n,(∫ξ,c ξ*𝓕 (g n) ξ)=g n x:=by
    intro n
    conv_rhs => rw [←(hg n).continuous.fourier_inversion (hg n).integrable (hg n).fourier]
    rw [Real.fourierIntegralInv_eq']
    simp only [c,smul_eq_mul]
  have heF:(∫ξ,c ξ*𝓕 f ξ)=f x:=by
    conv_rhs => rw [←hf.continuous.fourier_inversion hf.integrable hf.fourier]
    rw [Real.fourierIntegralInv_eq']
    simp only [c,smul_eq_mul]
  simpa only [he,heF] using h
end
end R324
