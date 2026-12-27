import Caloric.ActualJWLevelFluxEntropy

/-! Concrete non-boundary JW contour receiver: the actual two-piece
Green potential generates a genuine smooth periodic level curve
with exact physical mass flux, exact orientation and Green entropy
height correction, and the true quantitative logarithmic upper
bound. It does not assume a level curve, its flux or its winding. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

theorem jwTwoPiecePotential_hasFDerivAt_cauchy (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K J:Set ℂ}(hK:IsCompact K)(hJ:IsCompact J)(γ:ℝ){z:ℂ}
    (hzK:z∉K)(hzJ:z∉J):
    HasFDerivAt (jwTwoPiecePotential μ K J γ) (jwReForm (jwCauchy μ K z+jwCauchy μ J z)) z:=by
  obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK hzK
  obtain ⟨η,hη,hSep'⟩:=jwExterior_compact_separation hJ hzJ
  have hD:HasFDerivAt (jwTwoPiecePotential μ K J γ)
      (jwExteriorPotentialDerivative μ K z+jwExteriorPotentialDerivative μ J z) z:=
    ((jwExteriorPotential_hasFDerivAt μ hK hδ hSep).add
      (jwExteriorPotential_hasFDerivAt μ hJ hη hSep')).add_const γ
  have hEq:jwExteriorPotentialDerivative μ K z+jwExteriorPotentialDerivative μ J z=
      jwReForm (jwCauchy μ K z+jwCauchy μ J z):=by
    ext e
    rw [ContinuousLinearMap.add_apply,jwExteriorPotentialDerivative_cauchy μ hK hδ hSep,
      jwExteriorPotentialDerivative_cauchy μ hJ hη hSep',jwReForm_apply,mul_add,Complex.add_re]
  rwa [hEq] at hD

theorem jwReForm_norm (C:ℂ):‖jwReForm C‖=‖C‖:=by
  simp [jwReForm,innerSL_apply_norm,Complex.norm_conj]

theorem jwRadialPositiveEntropy_upper (C:ℂ→ℂ)(P:ℝ→ℂ)
    (hP:ContDiff ℝ 2 P)(hC:Continuous (C∘P))
    (hN:∀θ,C (P θ)≠0)(hFlux:∀θ,0≤(C (P θ)*deriv P θ).im)
    {B:ℝ}(hB:0<B)(hBound:∀θ,‖C (P θ)‖≤B):
    (∫θ in (0:ℝ)..2*π,max 0 (Real.log ‖C (P θ)‖)*(C (P θ)*deriv P θ).im)≤
      max 0 (Real.log B)*jwRadialFlux C P:=by
  have hLog:Continuous (fun θ=>Real.log ‖C (P θ)‖):=
    hC.norm.log (fun θ=>norm_ne_zero_iff.mpr (hN θ))
  have hF:Continuous (fun θ=>(C (P θ)*deriv P θ).im):=
    Complex.continuous_im.comp (hC.mul (hP.continuous_deriv (by norm_num)))
  have hLogPlus:Continuous (fun θ=>max 0 (Real.log ‖C (P θ)‖)):=
    continuous_const.max hLog
  unfold jwRadialFlux
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((hLogPlus.mul hF).intervalIntegrable _ _) ((continuous_const.mul hF).intervalIntegrable _ _)
  intro θ _
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl
    (Real.log_le_log (norm_pos_iff.mpr (hN θ)) (hBound θ))) (hFlux θ)

theorem jw_actual_nonboundary_flux_entropy (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K J:Set ℂ}(hK:IsCompact K)(hJ:IsCompact J)(c:ℂ){r α L D M γ:ℝ}
    (hr:0≤r)(hα:0<α)(hrα:2*r≤α)(hL:α<L)
    (hD:0<D)(hFarScale:L≤D/2)(hM:0≤M)(N:ℕ)
    (hInner:∀a∈K,‖a-c‖≤r)(hMass:0<(μ K).toReal)
    (hFar:∀a∈J,D≤dist a c ∧ dist a c<(2:ℝ)^N*D)
    (hGrowth:∀j<N,(μ.restrict J).real (ball c ((2:ℝ)^(j+1)*D))≤M*((2:ℝ)^(j+1)*D))
    (hLog:4≤Real.log L-Real.log α)(hBudget:(4*M*N)*L≤(μ K).toReal/4):
    let G:=jwTwoPiecePotential μ K J γ
    let C:=fun z=>jwCauchy μ K z+jwCauchy μ J z
    let C₁:=fun z=>jwCauchyDeriv μ K z+jwCauchyDeriv μ J z
    let B:ℝ:=(μ K).toReal/(α-r)+4*M*N
    ∃h:ℝ,∃ρ:ℝ→ℝ,
      let P:=jwRadialGraph c ρ
      ContDiff ℝ 2 ρ ∧ Function.Periodic ρ (2*π) ∧
      (∀θ,ρ θ∈Ioo α L ∧ G (P θ)=h) ∧
      (∀θ,‖C (P θ)‖≤B) ∧
      (∀θ,(C (P θ)*deriv P θ).im=‖C (P θ)‖*‖deriv P θ‖) ∧
      jwRadialFlux C P=2*π*(μ K).toReal ∧
      jwRadialGreenIntegral G C (fun z=>C₁ z/C z) P=jwRadialEntropy C P+2*π*h ∧
      (∫θ in (0:ℝ)..2*π,max 0 (Real.log ‖C (P θ)‖)*‖C (P θ)‖*‖deriv P θ‖)≤
        max 0 (Real.log B)*(2*π*(μ K).toReal):=by
  let G:=jwTwoPiecePotential μ K J γ
  let C:=fun z=>jwCauchy μ K z+jwCauchy μ J z
  let C₁:=fun z=>jwCauchyDeriv μ K z+jwCauchyDeriv μ J z
  let B:ℝ:=(μ K).toReal/(α-r)+4*M*N
  obtain ⟨h,ρ,hρ,hPer,hLev,hPC,hPP,hReg,hRad',hGrad⟩:=
    jw_actual_smooth_nonboundary_level μ hK hJ c hr hα hrα hL hD hFarScale hM N
      hInner hMass hFar hGrowth hLog hBudget
  let P:=jwRadialGraph c ρ
  have hPos (θ:ℝ):0<ρ θ:=hα.trans (hLev θ).1.1
  have hInside (θ:ℝ)(a:ℂ)(ha:a∈K):‖a-c‖<ρ θ:=(hInner a ha).trans_lt ((by linarith only [hr,hrα] : r≤α).trans_lt (hLev θ).1.1)
  have hOutside (θ:ℝ)(a:ℂ)(ha:a∈J):ρ θ<‖a-c‖:=by
    have hh: D≤‖a-c‖:=by simpa only [dist_eq_norm] using (hFar a ha).1
    exact (hLev θ).1.2.trans_le (hFarScale.trans ((by linarith : D/2≤D).trans hh))
  have hOffK (θ:ℝ):P θ∉K:=fun hz=>jw_radial_graph_get_ne (fun t=>(hPos t).le)
    (fun t=>(hInside t (P θ) hz).ne') θ rfl
  have hOffJ (θ:ℝ):P θ∉J:=fun hz=>jw_radial_graph_get_ne (fun t=>(hPos t).le)
    (fun t=>(hOutside t (P θ) hz).ne) θ rfl
  have hGD (θ:ℝ):HasFDerivAt G (jwReForm (C (P θ))) (P θ):=
    jwTwoPiecePotential_hasFDerivAt_cauchy μ hK hJ γ (hOffK θ) (hOffJ θ)
  have hBound (θ:ℝ):‖C (P θ)‖≤B:=by
    have hh:=hGrad θ
    rw [(hGD θ).fderiv,jwReForm_norm] at hh
    exact hh
  have hRad (θ:ℝ):0<(C (P θ)*circleMap 0 1 θ).re:=
    (div_pos hMass (mul_pos (by norm_num) (hα.trans hL))).trans_le (hRad' θ)
  have hCD (θ:ℝ):HasDerivAt C (C₁ (P θ)) (P θ):=by
    obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK (hOffK θ)
    obtain ⟨η,hη,hSep'⟩:=jwExterior_compact_separation hJ (hOffJ θ)
    exact (jwCauchy_hasDerivAt μ hK hδ hSep).add (jwCauchy_hasDerivAt μ hJ hη hSep')
  have hCC:Continuous (C∘P):=continuous_iff_continuousAt.mpr (fun θ=>
    (hCD θ).continuousAt.comp hPC.continuous.continuousAt)
  have hC₁C:Continuous (C₁∘P):=by
    rw [continuous_iff_continuousAt]
    intro θ
    exact ((jwCauchyDeriv_differentiableAt_exterior μ hK (hOffK θ)).continuousAt.add
      (jwCauchyDeriv_differentiableAt_exterior μ hJ (hOffJ θ)).continuousAt).comp
      hPC.continuous.continuousAt
  have hN (θ:ℝ):C (P θ)≠0:=by
    intro hh
    have hR:=hRad θ
    rw [hh,zero_mul,Complex.zero_re] at hR
    exact lt_irrefl _ hR
  have hB:0<B:=by
    unfold B
    exact add_pos_of_pos_of_nonneg (div_pos hMass (by linarith)) (by positivity)
  have hPV (θ:ℝ):(C (P θ)*deriv P θ).im=‖C (P θ)‖*‖deriv P θ‖:=
    jw_radial_level_cauchy_flux_pointwise G C c ρ hρ hPos h (fun θ=>(hLev θ).2) hGD hRad θ
  have hFlux:=jw_actual_radial_twoPiece_flux μ hK hJ c ρ hρ hPer (fun θ=>(hPos θ).le)
    hInside hOutside
  have hEnt:=jw_actual_radial_green_entropy G C C₁ P hPC hPP h (fun θ=>(hLev θ).2) hCD hC₁C hRad
  have hPlus:=jwRadialPositiveEntropy_upper C P hPC hCC hN (fun θ=>by rw [hPV];positivity) hB hBound
  have hCorr:(∫θ in (0:ℝ)..2*π,max 0 (Real.log ‖C (P θ)‖)*(C (P θ)*deriv P θ).im)=
      ∫θ in (0:ℝ)..2*π,max 0 (Real.log ‖C (P θ)‖)*‖C (P θ)‖*‖deriv P θ‖:=by
    simp_rw [hPV,mul_assoc]
  rw [hCorr,hFlux] at hPlus
  exact ⟨h,ρ,hρ,hPer,hLev,hBound,hPV,hFlux,hEnt,hPlus⟩

end Caloric.Actual
