import Caloric.ActualJWDiscInversePotential
import Mathlib.Analysis.Calculus.Deriv.Star
import Caloric.ActualJWPoissonMaximum

/-! A true disk-inversion boundary trace. The exterior Green trace
is already proved for actual equilibrium, including exceptional
capacity-zero points. Its inversion produces a continuous boundary
datum for the inside harmonic comparison, and the reflected far
potential is genuinely harmonic. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxHeartbeats 1800000

theorem jwExteriorPotential_conj_affine_harmonicAt (μ:Measure ℂ)[IsFiniteMeasure μ]
    {J:Set ℂ}(hJ:IsCompact J)(c:ℂ){w:ℂ}(hOff:c+conj w∉J):
    HarmonicAt (fun u=>jwExteriorPotential μ J (c+conj u)) w:=by
  obtain ⟨F,hF,hEq⟩:=jwExteriorPotential_local_primitive μ hJ hOff
  have hAff:AnalyticAt ℂ (fun u:ℂ=>c+u) (conj w):=by fun_prop
  have hComp:AnalyticAt ℂ (fun u=>F (c+u)) (conj w):=hF.comp hAff
  have hD:∀ᶠu in 𝓝 (conj w),DifferentiableAt ℂ (fun u=>F (c+u)) u:=
    analyticAt_iff_eventually_differentiableAt.mp hComp
  have hA:AnalyticAt ℂ (conj∘(fun u=>F (c+u))∘conj) w:=by
    apply analyticAt_iff_eventually_differentiableAt.mpr
    have hT:=Complex.continuous_conj.continuousAt (x:=w)
    filter_upwards [hT.tendsto hD] with u hu
    exact differentiableAt_conj_conj_iff.mpr hu
  have hH:HarmonicAt (fun u=>(F (c+conj u)).re) w:=by
    simpa only [Function.comp_apply,Complex.conj_re] using hA.harmonicAt_re
  have hC:ContinuousAt (fun u:ℂ=>c+conj u) w:=continuous_const.add
    Complex.continuous_conj |>.continuousAt
  have hEv:(fun u=>jwExteriorPotential μ J (c+conj u))=ᶠ[𝓝 w]
      (fun u=>(F (c+conj u)).re):=hC.tendsto hEq
  exact (harmonicAt_congr_nhds hEv).mpr hH

def jwDiscInverseBoundary (μ:Measure ℂ)(A J:Set ℂ)(c:ℂ)(r γ:ℝ)(w:ℂ):ℝ:=
  -jwExteriorPotential μ J (c+conj w)-γ-(μ A).toReal*Real.log r

theorem jwDiscInverseBoundary_harmonicAt (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hJ:IsCompact J)(c:ℂ)(r γ:ℝ){w:ℂ}(hOff:c+conj w∉J):
    HarmonicAt (jwDiscInverseBoundary μ A J c r γ) w:=
  (((jwExteriorPotential_conj_affine_harmonicAt μ hJ c hOff).neg).sub
    (harmonicAt_const γ)).sub (harmonicAt_const ((μ A).toReal*Real.log r))

theorem jwDiscInversion_tendsto_annulus (c:ℂ){r R:ℝ}(hr:0<r)(hR:r<R)
    {w:ℂ}(hw:w∈sphere (0:ℂ) r):
    Tendsto (jwDiscInversion c r) (𝓝[ball 0 r] w)
      (𝓝[jwAnnulus c r R] (c+conj w)):=by
  have hN:‖w‖=r:=by simpa [mem_sphere,dist_zero_right] using hw
  have hwNe:w≠0:=norm_ne_zero_iff.mp (by rw [hN];exact hr.ne')
  have hInv:=jwDiscInversion_circle c hr hN
  have hC:ContinuousAt (jwDiscInversion c r) w:=
    (jwDiscInversion_analyticAt c r hwNe).continuousAt
  have hT:Tendsto (jwDiscInversion c r) (𝓝[ball 0 r] w) (𝓝 (c+conj w)):=by
    rw [←hInv]
    exact hC.continuousWithinAt
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hT,?_⟩
  have hU:‖c+conj w-c‖<R:=by
    rw [add_sub_cancel_left,Complex.norm_conj,hN];exact hR
  have hEv:=hT.eventually (isOpen_ball.mem_nhds (show c+conj w∈ball c R from
    mem_ball.mpr (by rwa [dist_eq_norm])))
  have hBall:∀ᶠu in 𝓝[ball 0 r] w,u∈ball 0 r:=self_mem_nhdsWithin
  have hNe:∀ᶠu in 𝓝[ball 0 r] w,u≠0:=
    (show ∀ᶠu in 𝓝 w,u≠0 from isOpen_compl_singleton.mem_nhds hwNe).filter_mono nhdsWithin_le_nhds
  filter_upwards [hEv,hBall,hNe] with u hu hU hNu
  apply (jwAnnulus_mem c _ r R).mpr
  constructor
  · rw [jwDiscInversion_norm]
    apply (lt_div_iff₀ (norm_pos_iff.mpr hNu)).2
    have hNorm:‖u‖<r:=by simpa [mem_ball,dist_zero_right] using hU
    nlinarith [mul_pos hr (sub_pos.mpr hNorm)]
  · simpa [mem_ball,dist_eq_norm] using hu

theorem jwDiscInversePotential_trace (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hJ:IsCompact J)(c:ℂ){r R D:ℝ}(hr:0<r)(hR:r<R)(hD:r<D)
    (hFar:∀a∈J,D≤‖a-c‖)(γ:ℝ)
    (hTrace:∀y∈sphere c r,Tendsto (jwTwoPiecePotential μ A J γ)
      (𝓝[jwAnnulus c r R] y) (𝓝 0))
    {w:ℂ}(hw:w∈sphere (0:ℂ) r):
    Tendsto (jwDiscInversePotential μ A c r) (𝓝[ball 0 r] w)
      (𝓝 (jwDiscInverseBoundary μ A J c r γ w)):=by
  let T:=jwDiscInversion c r
  let V:=jwExteriorPotential μ J
  let G:=jwTwoPiecePotential μ A J γ
  let m:ℝ:=(μ A).toReal
  have hN:‖w‖=r:=by simpa [mem_sphere,dist_zero_right] using hw
  have hY:c+conj w∈sphere c r:=by rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,Complex.norm_conj,hN]
  have hyN:‖c+conj w-c‖=r:=by simpa [mem_sphere,dist_eq_norm] using hY
  have hOff:c+conj w∉J:=fun h=>by linarith [hFar _ h]
  have hH:=jwDiscInversion_tendsto_annulus c hr hR hw
  have hG: Tendsto (G∘T) (𝓝[ball 0 r] w) (𝓝 0):=
    (hTrace _ hY).comp hH
  have hVN:ContinuousAt V (c+conj w):=
    (jwExteriorPotential_harmonicAt μ hJ hOff).1.continuousAt
  have hHT:Tendsto T (𝓝[ball 0 r] w) (𝓝 (c+conj w)):=
    hH.mono_right nhdsWithin_le_nhds
  have hV:Tendsto (V∘T) (𝓝[ball 0 r] w) (𝓝 (V (c+conj w))):=hVN.tendsto.comp hHT
  have hLC:ContinuousAt (fun y:ℂ=>Real.log ‖y-c‖) (c+conj w):=
    ContinuousAt.comp (f:=fun y:ℂ=>‖y-c‖) (g:=Real.log)
      (Real.continuousAt_log (by rw [hyN];exact hr.ne'))
      (continuous_id.sub continuous_const).norm.continuousAt
  have hL:Tendsto (fun u=>Real.log ‖T u-c‖) (𝓝[ball 0 r] w) (𝓝 (Real.log r)):=by
    have hT:=hLC.tendsto.comp hHT
    change Tendsto (fun u=>Real.log ‖T u-c‖) _ _ at hT
    rwa [hyN] at hT
  have hLimit:Tendsto (fun u=>G (T u)-V (T u)-γ-m*Real.log ‖T u-c‖)
      (𝓝[ball 0 r] w) (𝓝 (jwDiscInverseBoundary μ A J c r γ w)):=by
    simpa [jwDiscInverseBoundary,V,m] using ((hG.sub hV).sub tendsto_const_nhds).sub
      (tendsto_const_nhds.mul hL)
  have hwNe:w≠0:=norm_ne_zero_iff.mp (by rw [hN];exact hr.ne')
  have hEv:∀ᶠu in 𝓝[ball 0 r] w,u≠0:=
    (show ∀ᶠu in 𝓝 w,u≠0 from isOpen_compl_singleton.mem_nhds hwNe).filter_mono nhdsWithin_le_nhds
  apply hLimit.congr'
  filter_upwards [hEv] with u hu
  simp only [jwDiscInversePotential,if_neg hu,G,T,V,m,jwTwoPiecePotential]
  ring

end Caloric.Actual
