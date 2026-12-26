import Directional.RatioDyadicExhaustion
namespace Directional
open MeasureTheory Set Filter Real Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
variable {V P:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
  [MeasurableSpace P]
/-- Actual Fourier shift identity acting directly on an inverse-transform
representation; no spatial integrability of the receiver is assumed. -/
theorem shiftConvolution_inverse_fourier (ν:Measure P)[SigmaFinite ν]
    {h:P→ℂ}{z:P→V}{g:V→ℂ}(hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)
    (hmg:Measurable g)(hg:Integrable g)(x:V):
    shiftConvolution ν h z (𝓕⁻ g) x=𝓕⁻ (fun ξ=>shiftMultiplier ν h z ξ*g ξ) x:=by
  let E:V→ℂ:=fun ξ=>cexp (↑(2*π*⟪ξ,x⟫)*I)
  let A:P→V→ℂ:=fun p ξ=>cexp (↑(-2*π*⟪z p,ξ⟫)*I)
  have hE:Continuous E:=by fun_prop
  have hA:Measurable (fun t:P×V=>A t.1 t.2):=by
    unfold A
    exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      (((hmz.comp measurable_fst).inner measurable_snd).const_mul _)).mul_const _)
  have he:∀p: P,∀ξ:V,cexp (↑(2*π*⟪ξ,x-z p⟫)*I)=E ξ*A p ξ:=by
    intro p ξ
    unfold E A
    rw [←Complex.exp_add,inner_sub_right,real_inner_comm ξ (z p)]
    congr 1
    push_cast
    ring
  unfold shiftConvolution shiftMultiplier
  simp_rw [Real.fourierIntegralInv_eq',smul_eq_mul,he]
  simp_rw [←integral_const_mul]
  have hi:Integrable (fun t:P×V=>h t.1*(E t.2*A t.1 t.2*g t.2)) (ν.prod volume):=by
    have hB:Integrable (fun t:P×V=>‖h t.1‖*‖g t.2‖) (ν.prod volume):=hh.norm.mul_prod hg.norm
    apply hB.mono' ((hmh.comp measurable_fst).mul (((hE.measurable.comp measurable_snd).mul hA).mul
      (hmg.comp measurable_snd))).aestronglyMeasurable
    filter_upwards with t
    rw [norm_mul,norm_mul,norm_mul]
    have h1:‖E t.2‖=1:=by unfold E;rw [Complex.norm_exp];simp
    have h2:‖A t.1 t.2‖=1:=by unfold A;rw [Complex.norm_exp];simp
    simp only [Function.comp_apply,h1,h2,one_mul]
    exact le_rfl
  rw [←integral_prod _ hi,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with ξ
  calc
    _=∫p,h p*A p ξ*(E ξ*g ξ) ∂ν:=by apply integral_congr_ae;filter_upwards with p;ring
    _=E ξ*((∫p,h p*A p ξ ∂ν)*g ξ):=by rw [integral_mul_const];ring
end
end Directional
