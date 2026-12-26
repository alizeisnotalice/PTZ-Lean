import R324.ActualGaussianPlane
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2300000

lemma planeGaussian_charFun (v:ℝ≥0)(ξ:Plane):
    charFun (planeGaussian v) ξ=((Real.exp (-(v:ℝ)*‖ξ‖^2/2)):ℂ):=by
  let c:ℝ:=-(2*π)⁻¹
  have hc:0<2*π:=by positivity
  have hEq:charFun (planeGaussian v) ξ=gaussianMultiplier v (c•ξ):=by
    unfold charFun gaussianMultiplier shiftMultiplier
    simp only [id_eq,one_mul]
    apply integral_congr_ae (Eventually.of_forall _)
    intro x
    rw [inner_smul_right]
    change cexp (↑⟪x,ξ⟫*I)=cexp (↑(-2*π*(c*⟪x,ξ⟫))*I)
    have he:-2*π*(c*⟪x,ξ⟫)=⟪x,ξ⟫:=by
      unfold c
      field_simp [Real.pi_ne_zero]
      ring
    rw [he]
  rw [hEq,actual_gaussianMultiplier,norm_smul,Real.norm_eq_abs,abs_of_neg (by unfold c;exact neg_lt_zero.mpr (inv_pos.mpr hc))]
  congr 2
  unfold c
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- The actual normalized isotropic two-dimensional Gaussian probability
is a genuine convolution semigroup, including zero variance. -/
theorem planeGaussian_conv (u v:ℝ≥0):(planeGaussian u).conv (planeGaussian v)=planeGaussian (u+v):=by
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_conv,planeGaussian_charFun,planeGaussian_charFun,planeGaussian_charFun,←Complex.ofReal_mul,←Real.exp_add]
  congr 2
  push_cast
  ring

def heatConvolution (v:ℝ≥0)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∫z,f (x-z) ∂planeGaussian v
lemma heatConvolution_eq_shift (v:ℝ≥0)(f:Plane→ℂ):
    heatConvolution v f=shiftConvolution (planeGaussian v) (fun _=>1) id f:=by
  funext x
  simp [heatConvolution,shiftConvolution]
lemma heatConvolution_integrable (v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f):
    Integrable (heatConvolution v f):=by
  rw [heatConvolution_eq_shift]
  exact shiftConvolution_integrable (planeGaussian v) measurable_const (integrable_const _) measurable_id hmf hf
lemma heatConvolution_continuous (v:ℝ≥0){f:Plane→ℂ}(hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖≤M):
    Continuous (heatConvolution v f):=by
  rw [heatConvolution_eq_shift]
  exact shiftConvolution_continuous (planeGaussian v) (integrable_const _) measurable_id hf hM
lemma heatConvolution_bound (v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    ‖heatConvolution v f x‖≤M:=by
  rw [heatConvolution_eq_shift]
  have h:=shiftConvolution_bound (planeGaussian v) (fun _:Plane=>(1:ℂ)) id f (integrable_const _) measurable_id hmf hM x
  simpa using h
lemma heatConvolution_fourier (v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f)(ξ:Plane):
    𝓕 (heatConvolution v f) ξ=(Real.exp (-2*π^2*(v:ℝ)*‖ξ‖^2):ℂ)*𝓕 f ξ:=by
  rw [heatConvolution_eq_shift,actual_shiftConvolution_fourier (planeGaussian v) measurable_const (integrable_const _) measurable_id hmf hf]
  exact congrArg (fun z:ℂ=>z*𝓕 f ξ) (actual_gaussianMultiplier v ξ)

theorem actual_heat_semigroup (u v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    heatConvolution u (heatConvolution v f) x=heatConvolution (u+v) f x:=by
  unfold heatConvolution
  have hF:Measurable (fun p:Plane×Plane=>f (x-p.1-p.2)):=
    hmf.comp ((measurable_const.sub measurable_fst).sub measurable_snd)
  have hI:Integrable (fun p:Plane×Plane=>f (x-p.1-p.2)) ((planeGaussian u).prod (planeGaussian v)):=
    (integrable_const M).mono' hF.aestronglyMeasurable (Eventually.of_forall fun _=>hM _)
  have hB:Integrable (fun z:Plane=>f (x-z)) ((planeGaussian u).conv (planeGaussian v)):=
    (integrable_const M).mono' (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (Eventually.of_forall fun _=>hM _)
  rw [←planeGaussian_conv,integral_conv (f:=fun z:Plane=>f (x-z)) hB]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  apply integral_congr_ae (Eventually.of_forall _)
  intro y
  rw [sub_sub]
end
end R324
