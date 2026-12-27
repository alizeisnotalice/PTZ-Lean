import Caloric.ActualJWOuterCircleLimit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! Genuine closed Green one-form off the actual compact carrier
and off the critical zeros.  This is the local analytic cancellation
behind JW Lemma 3.1.  Closedness follows by differentiating the actual
log potential, Cauchy transform and log modulus and by the exact
complex multiplication identity.  It does not replace global
boundary homology, residue weights, or the argument principle with
an assumption. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate RealInnerProductSpace unitInterval
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

def jwReForm (C:ℂ):ℂ→L[ℝ]ℝ:=innerSL ℝ (conj C)

def jwImForm:ℂ→L[ℝ](ℂ→L[ℝ]ℝ):=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp
    (ContinuousLinearMap.mul ℝ ℂ)

theorem jwReForm_apply (C w:ℂ):jwReForm C w=(w*C).re:=by
  rw [jwReForm,innerSL_apply_apply,real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  simp

theorem jwImForm_apply (C w:ℂ):jwImForm C w=(C*w).im:=by
  simp [jwImForm,ContinuousLinearMap.compL_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.mul_apply']

def jwGreenOneForm (G L:ℂ→ℝ)(C H:ℂ→ℂ)(z:ℂ):ℂ→L[ℝ]ℝ:=
  L z • jwImForm (C z)-G z • jwImForm (H z)

theorem jwGreenOneForm_apply (G L:ℂ→ℝ)(C H:ℂ→ℂ)(z w:ℂ):
    jwGreenOneForm G L C H z w=
      L z*(C z*w).im-G z*(H z*w).im:=by
  simp [jwGreenOneForm,jwImForm_apply,smul_eq_mul]

/-- Abstract algebraic differential identity whose hypotheses are
the actual first derivatives, NOT the sought Green/closedness
identity. Its use for the genuine potentials is discharged below. -/
theorem jwGreenOneForm_closed_of_derivatives {G L:ℂ→ℝ}{C H:ℂ→ℂ}
    {z C₁ H₁:ℂ}(hG:HasFDerivAt G (jwReForm (C z)) z)
    (hL:HasFDerivAt L (jwReForm (H z)) z)
    (hC:HasDerivAt C C₁ z)(hH:HasDerivAt H H₁ z):
    (DifferentiableAt ℝ (jwGreenOneForm G L C H) z) ∧
    ∀w v:ℂ,fderiv ℝ (jwGreenOneForm G L C H) z w v=
      fderiv ℝ (jwGreenOneForm G L C H) z v w:=by
  have hCr:=hC.hasFDerivAt.restrictScalars ℝ
  have hHr:=hH.hasFDerivAt.restrictScalars ℝ
  have hIC:=jwImForm.hasFDerivAt.comp z hCr
  have hIH:=jwImForm.hasFDerivAt.comp z hHr
  have hω:HasFDerivAt (jwGreenOneForm G L C H)
      ((L z • (jwImForm.comp ((ContinuousLinearMap.toSpanSingleton ℂ C₁).restrictScalars ℝ))+
          (jwReForm (H z)).smulRight (jwImForm (C z)))-
       (G z • (jwImForm.comp ((ContinuousLinearMap.toSpanSingleton ℂ H₁).restrictScalars ℝ))+
          (jwReForm (C z)).smulRight (jwImForm (H z)))) z:=
    (hL.smul hIC).sub (hG.smul hIH)
  refine ⟨hω.differentiableAt,?_⟩
  intro w v
  rw [hω.fderiv]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,jwReForm_apply,jwImForm_apply]
  simp only [Complex.mul_im,Complex.mul_re]
  ring

theorem jwExterior_compact_separation {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K):
    ∃δ>0,∀a∈K,δ≤‖z-a‖:=by
  have hOpen:IsOpen Kᶜ:=hK.isClosed.isOpen_compl
  obtain ⟨δ,hδ,hSub⟩:=Metric.isOpen_iff.mp hOpen z hz
  refine ⟨δ,hδ,?_⟩
  intro a ha
  apply le_of_not_gt
  intro hh
  have hb:a∈ball z δ:=mem_ball.mpr (by simpa only [dist_eq_norm,norm_sub_rev] using hh)
  exact (hSub hb) ha

theorem jwCauchy_differentiableOn_exterior (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K):DifferentiableOn ℂ (jwCauchy μ K) Kᶜ:=by
  intro z hz
  obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK hz
  exact (jwCauchy_hasDerivAt μ hK hδ hSep).differentiableAt.differentiableWithinAt

theorem jwCauchyDeriv_differentiableAt_exterior (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K):
    DifferentiableAt ℂ (jwCauchyDeriv μ K) z:=by
  have hopen:IsOpen Kᶜ:=hK.isClosed.isOpen_compl
  have hd: DifferentiableAt ℂ (deriv (jwCauchy μ K)) z:=
    ((jwCauchy_differentiableOn_exterior μ hK).deriv hopen z hz).differentiableAt (hopen.mem_nhds hz)
  have he:jwCauchyDeriv μ K=ᶠ[𝓝 z]deriv (jwCauchy μ K):=by
    filter_upwards [hopen.mem_nhds hz] with w hw
    obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK hw
    exact (jwCauchy_hasDerivAt μ hK hδ hSep).deriv.symm
  exact (hd.hasDerivAt.congr_of_eventuallyEq he).differentiableAt

theorem jwCauchy_logNorm_hasFDerivAt (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖)(hne:jwCauchy μ K z≠0):
    HasFDerivAt (fun w=>Real.log ‖jwCauchy μ K w‖)
      (jwReForm (jwCauchyDeriv μ K z/jwCauchy μ K z)) z:=by
  let C:=jwCauchy μ K
  let C₁:=jwCauchyDeriv μ K z
  have hc:HasDerivAt C C₁ z:=jwCauchy_hasDerivAt μ hK hδ hSep
  have hCr:=hc.hasFDerivAt.restrictScalars ℝ
  have hl:HasFDerivAt (fun w:ℂ=>jwExteriorLog w 0) (jwLogDifferential (C z) 0) (C z):=
    jwExteriorLog_hasFDerivAt hne
  have hComp:=hl.comp z hCr
  have hEq:(jwLogDifferential (C z) 0).comp
      ((ContinuousLinearMap.toSpanSingleton ℂ C₁).restrictScalars ℝ)=
      jwReForm (C₁/C z):=by
    ext w
    change jwLogDifferential (C z) 0 (w*C₁)=jwReForm (C₁/C z) w
    rw [jwLogDifferential_complex_apply,jwReForm_apply,jwCauchyKernel,sub_zero,div_eq_mul_inv]
    ring
  rw [hEq] at hComp
  simpa [Function.comp_def,jwExteriorLog] using hComp

/-- True Green one-form closedness for the log-potential plus Robin
constant of any finite positive compact measure, on the actual
noncritical exterior. The harmonic-measure identity for the Green
potential is not needed for this derivative theorem. -/
theorem jw_actual_GreenOneForm_closed (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K)(hne:jwCauchy μ K z≠0)(γ:ℝ):
    let G:ℂ→ℝ:=fun w=>jwExteriorPotential μ K w+γ
    let L:ℂ→ℝ:=fun w=>Real.log ‖jwCauchy μ K w‖
    let C:=jwCauchy μ K
    let H:=fun w=>jwCauchyDeriv μ K w/jwCauchy μ K w
    DifferentiableAt ℝ (jwGreenOneForm G L C H) z ∧
    ∀w v:ℂ,fderiv ℝ (jwGreenOneForm G L C H) z w v=
      fderiv ℝ (jwGreenOneForm G L C H) z v w:=by
  obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK hz
  have hc:=jwCauchy_hasDerivAt μ hK hδ hSep
  have hd:HasDerivAt (jwCauchyDeriv μ K) (deriv (jwCauchyDeriv μ K) z) z:=
    (jwCauchyDeriv_differentiableAt_exterior μ hK hz).hasDerivAt
  have hH:=hd.div hc hne
  have hG:= (jwExteriorPotential_hasFDerivAt μ hK hδ hSep).add_const γ
  rw [jwExteriorPotentialDerivative_eq_inner_cauchy μ hK hδ hSep] at hG
  exact jwGreenOneForm_closed_of_derivatives hG
    (jwCauchy_logNorm_hasFDerivAt μ hK hδ hSep hne) hc hH

def jwActualGreenOneForm (μ:Measure ℂ)(K:Set ℂ)(γ:ℝ)(z:ℂ):ℂ→L[ℝ]ℝ:=
  jwGreenOneForm (fun w=>jwExteriorPotential μ K w+γ)
    (fun w=>Real.log ‖jwCauchy μ K w‖) (jwCauchy μ K)
    (fun w=>jwCauchyDeriv μ K w/jwCauchy μ K w) z

/-- Actual closed Green form integrated on the four sides of any
smooth homotopy whose closed image neighborhood stays off both the
compact carrier and critical zeros.  This is a genuine differential
Stokes receiver; the global planar decomposition into such pieces
and the local critical residues are separate proof obligations. -/
theorem jwActualGreenOneForm_homotopy (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(γ:ℝ)
    {a b c d:ℂ}{p:Path a b}{q:Path c d}
    (φ:(p: C(I,ℂ)).Homotopy q){t:Set ℂ}
    (hSafe:∀z∈closure t,z∉K ∧ jwCauchy μ K z≠0)
    (hφ:∀s∈Ioo (0:I) 1,∀u∈Ioo (0:I) 1,φ (s,u)∈t)
    (hSmooth:ContDiffOn ℝ 2
      (fun xy:ℝ×ℝ=>Set.IccExtend zero_le_one (φ.extend xy.1) xy.2) (Icc 0 1)):
    curveIntegral (jwActualGreenOneForm μ K γ) p+
      curveIntegral (jwActualGreenOneForm μ K γ) (φ.evalAt 1)=
    curveIntegral (jwActualGreenOneForm μ K γ) q+
      curveIntegral (jwActualGreenOneForm μ K γ) (φ.evalAt 0):=by
  let ω:=jwActualGreenOneForm μ K γ
  have hD(z:ℂ)(hz:z∈closure t):
      DifferentiableAt ℝ ω z ∧ ∀w v:ℂ,fderiv ℝ ω z w v=fderiv ℝ ω z v w:=
    jw_actual_GreenOneForm_closed μ hK (hSafe z hz).1 (hSafe z hz).2 γ
  exact φ.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt hφ
    (dω:=fun z=>fderiv ℝ ω z)
    (fun z hz=>(hD z (subset_closure hz)).1.hasFDerivAt.hasFDerivWithinAt)
    (fun z hz=>(hD z hz).1.continuousAt.continuousWithinAt)
    (fun z hz w _ v _=>(hD z (subset_closure hz)).2 w v) hSmooth

end Caloric.Actual
