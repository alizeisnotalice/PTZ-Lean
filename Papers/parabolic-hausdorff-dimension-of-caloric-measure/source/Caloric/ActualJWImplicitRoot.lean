import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! A continuous actual real root of a locally C² equation with a
nonzero vertical derivative is itself C². This uses the genuine
implicit-function theorem and uniqueness of the local root, not
an asserted smooth parametrization. -/
noncomputable section
open scoped Topology
namespace Caloric.Actual
open Set Filter Real Complex

theorem jw_real_scalar_CLM_invertible (L:ℝ→L[ℝ]ℝ)(hL:L 1≠0):
    L.IsInvertible:=by
  have hScalar (t:ℝ):L t=t*L 1:=by
    calc
      L t=L (t • (1:ℝ)):=by simp
      _=t • L 1:=map_smul _ _ _
      _=t*L 1:=rfl
  let B:ℝ→L[ℝ]ℝ:=(L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=B)
  · apply ContinuousLinearMap.ext
    intro x
    change L ((L 1)⁻¹*x)=x
    rw [hScalar ((L 1)⁻¹*x)]
    field_simp [hL] <;> ring
  · apply ContinuousLinearMap.ext
    intro x
    change (L 1)⁻¹*L x=x
    rw [hScalar x]
    field_simp [hL] <;> ring

theorem jw_contDiff_monotone_root {F:ℝ×ℝ→ℝ}{ρ:ℝ→ℝ}{h:ℝ}
    (hρ:Continuous ρ)(hEq:∀θ,F (θ,ρ θ)=h)
    (hSmooth:∀θ,ContDiffAt ℝ 2 F (θ,ρ θ))
    (hNonzero:∀θ,fderiv ℝ F (θ,ρ θ) (0,1)≠0):
    ContDiff ℝ 2 ρ:=by
  rw [contDiff_iff_contDiffAt]
  intro θ
  let u:ℝ×ℝ:=(θ,ρ θ)
  have hc:ContDiffAt ℝ 2 F u:=hSmooth θ
  have hInv:(fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible:=by
    apply jw_real_scalar_CLM_invertible
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] using hNonzero θ
  have hOrder:(2:WithTop ℕ∞)≠0:=by norm_num
  let ψ:=hc.implicitFunction hOrder hInv
  have hψ:ContDiffAt ℝ 2 ψ θ:=hc.contDiffAt_implicitFunction hOrder hInv
  have hT:Tendsto (fun t:ℝ=>(t,ρ t)) (𝓝 θ) (𝓝 u):=
    (continuous_id.prodMk hρ).continuousAt
  have hEv:=hT.eventually (hc.eventually_apply_eq_iff_implicitFunction hOrder hInv)
  have hSame:ρ=ᶠ[𝓝 θ]ψ:=by
    filter_upwards [hEv] with t ht
    exact (ht.mp ((hEq t).trans (hEq θ).symm)).symm
  exact hψ.congr_of_eventuallyEq hSame

def jwAngleDirection (θ:ℝ): {e:ℂ // ‖e‖=1}:=
  ⟨circleMap 0 1 θ,by rw [norm_circleMap_zero];norm_num⟩

theorem jwAngleDirection_continuous:Continuous jwAngleDirection:=
  (continuous_circleMap 0 1).subtype_mk _

theorem jwAngleDirection_periodic:Function.Periodic jwAngleDirection (2*π):=by
  intro θ
  apply Subtype.ext
  exact periodic_circleMap 0 1 θ

def jwRadialGraph (c:ℂ)(ρ:ℝ→ℝ)(θ:ℝ):ℂ:=c+ρ θ • circleMap 0 1 θ

theorem jwRadialGraph_contDiff {c:ℂ}{ρ:ℝ→ℝ}(hρ:ContDiff ℝ 2 ρ):
    ContDiff ℝ 2 (jwRadialGraph c ρ):=
  contDiff_const.add (hρ.smul (contDiff_circleMap 0 1))

theorem jwRadialGraph_hasDerivAt {c:ℂ}{ρ:ℝ→ℝ}(hρ:ContDiff ℝ 2 ρ)(θ:ℝ):
    HasDerivAt (jwRadialGraph c ρ)
      (deriv ρ θ • circleMap 0 1 θ+ρ θ • (circleMap 0 1 θ*I)) θ:=by
  have hD:HasDerivAt ρ (deriv ρ θ) θ:=((hρ.differentiable (by norm_num)) θ).hasDerivAt
  have hh := (hD.smul (hasDerivAt_circleMap 0 1 θ)).const_add c
  change HasDerivAt (fun t=>c+ρ t • circleMap 0 1 t) _ θ at hh
  change HasDerivAt (fun t=>c+ρ t • circleMap 0 1 t) _ θ
  simpa only [add_comm] using hh

theorem jwRadialGraph_periodic {c:ℂ}{ρ:ℝ→ℝ}(hρ:Function.Periodic ρ (2*π)):
    Function.Periodic (jwRadialGraph c ρ) (2*π):=by
  intro θ
  simp only [jwRadialGraph,hρ θ,periodic_circleMap 0 1 θ]

theorem jwRadialGraph_radial_quotient (c:ℂ)(ρ:ℝ→ℝ)(θ:ℝ):
    (deriv ρ θ • circleMap 0 1 θ+ρ θ • (circleMap 0 1 θ*I))/circleMap 0 1 θ=
      ((deriv ρ θ:ℝ):ℂ)+(ρ θ:ℂ)*I:=by
  have hNe:circleMap 0 1 θ≠0:=by
    intro h; have hh:=norm_circleMap_zero 1 θ;rw [h,norm_zero] at hh;norm_num at hh
  simp only [Complex.real_smul]
  field_simp <;> ring

theorem jwRadialGraph_regular {c:ℂ}{ρ:ℝ→ℝ}(hρ:ContDiff ℝ 2 ρ)(hPos:∀θ,0<ρ θ)(θ:ℝ):
    deriv (jwRadialGraph c ρ) θ≠0:=by
  intro he
  have h:=congrArg Complex.im (jwRadialGraph_radial_quotient c ρ θ)
  rw [←(jwRadialGraph_hasDerivAt hρ θ).deriv,he,zero_div,Complex.zero_im,
    Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_im,Complex.I_re] at h
  simp at h
  exact (hPos θ).ne' h.symm

/-- Promote a true continuous circle-indexed radial level to a smooth
periodic real parameter whenever the actual radial derivative is
positive. The concrete log potential furnishes these inputs below. -/
theorem jw_smooth_radial_root (G:ℂ→ℝ)(c:ℂ){h:ℝ}
    (ρ:{e:ℂ // ‖e‖=1}→ℝ)(hρ:Continuous ρ)
    (hEq:∀e,G (c+ρ e • e.val)=h)
    (hSmooth:∀e,ContDiffAt ℝ 2 G (c+ρ e • e.val))
    (hPositive:∀e,0<fderiv ℝ G (c+ρ e • e.val) e.val):
    ContDiff ℝ 2 (ρ∘jwAngleDirection) ∧
    Function.Periodic (ρ∘jwAngleDirection) (2*π):=by
  let F:ℝ×ℝ→ℝ:=fun p=>G (c+p.2 • circleMap 0 1 p.1)
  let R:=ρ∘jwAngleDirection
  have hRC:Continuous R:=hρ.comp jwAngleDirection_continuous
  have hFR:∀θ,F (θ,R θ)=h:=fun θ=>hEq (jwAngleDirection θ)
  have hSmoothF:∀θ,ContDiffAt ℝ 2 F (θ,R θ):=by
    intro θ
    have hp:ContDiff ℝ 2 (fun p:ℝ×ℝ=>c+p.2 • circleMap 0 1 p.1):=
      contDiff_const.add (contDiff_snd.smul ((contDiff_circleMap 0 1).comp contDiff_fst))
    let Q:ℝ×ℝ→ℂ:=fun p=>c+p.2 • circleMap 0 1 p.1
    change ContDiffAt ℝ 2 (G∘Q) (θ,R θ)
    exact (hSmooth (jwAngleDirection θ)).comp (θ,R θ) (hp.contDiffAt)
  have hNZ:∀θ,fderiv ℝ F (θ,R θ) (0,1)≠0:=by
    intro θ
    let P:ℝ→ℂ:=fun t=>c+t • circleMap 0 1 θ
    have hP:HasDerivAt P (circleMap 0 1 θ) (R θ):=by
      simpa [P] using ((hasDerivAt_id (R θ)).smul_const (circleMap 0 1 θ)).const_add c
    have hG:HasFDerivAt G (fderiv ℝ G (P (R θ))) (P (R θ)):=
      ((hSmooth (jwAngleDirection θ)).differentiableAt (by norm_num)).hasFDerivAt
    have hD₁:=hG.comp_hasDerivAt (R θ) hP
    have hIn:HasDerivAt (fun t:ℝ=>(θ,t)) ((0,1):ℝ×ℝ) (R θ):=by
      simpa using HasDerivAt.prodMk (hasDerivAt_const (R θ) θ) (hasDerivAt_id (R θ))
    have hD₂:=((hSmoothF θ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (R θ) hIn
    have hEqD:fderiv ℝ F (θ,R θ) (0,1)=fderiv ℝ G (P (R θ)) (circleMap 0 1 θ):=
      hD₂.unique hD₁
    rw [hEqD]
    exact (hPositive (jwAngleDirection θ)).ne'
  exact ⟨jw_contDiff_monotone_root hRC hFR hSmoothF hNZ,
    fun θ=>congrArg ρ (jwAngleDirection_periodic θ)⟩

end Caloric.Actual
