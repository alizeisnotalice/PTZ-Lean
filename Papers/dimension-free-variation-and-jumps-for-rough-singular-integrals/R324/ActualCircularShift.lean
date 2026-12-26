import R324.ActualProjectedPhase
import R324.ActualAnnularSymbolEstimates
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2400000

def circularShift (r:ℝ)(z:Circle):Plane:=r•euclideanCircle z
lemma circularShift_measurable (r:ℝ):Measurable (circularShift r):=by
  have h:Measurable (fun z:Circle=>(z,(1:ℝ))):=measurable_id.prodMk measurable_const
  simpa [annulusShift,circularShift,Function.comp_def] using (annulusShift_measurable r).comp h

def circularConvolution (K:Circle→ℂ)(r:ℝ)(f:Plane→ℂ)(x:Plane):ℂ:=
  shiftConvolution circleProb K (circularShift r) f x

def circularSymbol (K:Circle→ℂ)(r:ℝ)(ξ:Plane):ℂ:=
  shiftMultiplier circleProb K (circularShift r) ξ

lemma circularShift_joint_measurable:Measurable (fun p:ℝ×Circle=>circularShift p.1 p.2):=by
  have h:Measurable (fun p:ℝ×Circle=>(p.2,p.1)):=(measurable_snd.prodMk measurable_fst)
  simpa [annulusShift,circularShift,Function.comp_def] using (annulusShift_measurable 1).comp h

lemma circularSymbol_joint_measurable {K:Circle→ℂ}(hK:Measurable K):
    Measurable (fun p:ℝ×Plane=>circularSymbol K p.1 p.2):=by
  let F:(ℝ×Plane)×Circle→ℂ:=fun p=>K p.2*cexp (↑(-2*π*⟪circularShift p.1.1 p.2,p.1.2⟫)*I)
  have hShift:Measurable (fun p:(ℝ×Plane)×Circle=>circularShift p.1.1 p.2):=
    circularShift_joint_measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hInner:Measurable (fun p:(ℝ×Plane)×Circle=>⟪circularShift p.1.1 p.2,p.1.2⟫):=
    continuous_inner.measurable.comp (hShift.prodMk (measurable_snd.comp measurable_fst))
  have hF:Measurable F:=(hK.comp measurable_snd).mul (continuous_exp.measurable.comp
     ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hInner)).mul_const I))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν:=circleProb)).measurable

lemma circularConvolution_joint_measurable {K:Circle→ℂ}{f:Plane→ℂ}(hK:Measurable K)(hf:Measurable f):
    Measurable (fun p:ℝ×Plane=>circularConvolution K p.1 f p.2):=by
  let F:(ℝ×Plane)×Circle→ℂ:=fun p=>K p.2*f (p.1.2-circularShift p.1.1 p.2)
  have hShift:Measurable (fun p:(ℝ×Plane)×Circle=>circularShift p.1.1 p.2):=
    circularShift_joint_measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hF:Measurable F:=(hK.comp measurable_snd).mul
    (hf.comp ((measurable_snd.comp measurable_fst).sub hShift))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν:=circleProb)).measurable

lemma circularSymbol_at_zero (K:Circle→ℂ)(r:ℝ):circularSymbol K r 0=∫z,K z ∂circleProb:=by
  unfold circularSymbol shiftMultiplier
  simp

theorem circularSymbol_phase_eq (K:Circle→ℂ)(R t:ℝ)(ξ:Plane)(hξ:0<‖ξ‖):
    circularSymbol K (R*t) ξ=projectedPhaseAverage K (2*π*R*‖ξ‖) (-conj (planeComplex ξ)/(‖ξ‖:ℂ)) t:=by
  let w:ℂ:=-conj (planeComplex ξ)/(‖ξ‖:ℂ)
  have hw:∀z:Circle,(2*π*R*‖ξ‖)*((z:ℂ)*w).re= -2*π*R*⟪euclideanCircle z,ξ⟫:=by
    intro z
    rw [circle_inner_planeComplex]
    unfold w
    have he:(z:ℂ)*(-conj (planeComplex ξ)/(‖ξ‖:ℂ))=-(z*conj (planeComplex ξ))*(↑‖ξ‖:ℂ)⁻¹:=by
      rw [div_eq_mul_inv];ring
    rw [he,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]
    field_simp [hξ.ne']
    <;> ring
  unfold circularSymbol shiftMultiplier projectedPhaseAverage
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  unfold circularShift oscPhase
  simp only [inner_smul_left,starRingEnd_apply,star_trivial]
  change K z*cexp (↑(-2*π*(R*t*⟪euclideanCircle z,ξ⟫))*I)=
    K z*cexp (↑((2*π*R*‖ξ‖)*((z:ℂ)*w).re)*(t:ℂ)*I)
  rw [hw]
  push_cast
  ring_nf
end
end R324
