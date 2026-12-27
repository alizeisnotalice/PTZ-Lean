import Caloric.ActualJWNonboundaryEntropy
import Caloric.ActualJWSmoothOfRoot
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
theorem jw_actual_nonboundary_flux_entropy_of_root (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K J:Set ℂ}(hK:IsCompact K)(hJ:IsCompact J)(c:ℂ){r α L D M γ:ℝ}
    (hr:0≤r)(hα:0<α)(hrα:2*r≤α)(hL:α<L)
    (hD:0<D)(hFarScale:L≤D/2)(hM:0≤M)(N:ℕ)
    (hInner:∀a∈K,‖a-c‖≤r)(hMass:0<(μ K).toReal)
    (hFar:∀a∈J,D≤dist a c ∧ dist a c<(2:ℝ)^N*D)
    (hGrowth:∀j<N,(μ.restrict J).real (ball c ((2:ℝ)^(j+1)*D))≤M*((2:ℝ)^(j+1)*D))
    (hBudget:(4*M*N)*L≤(μ K).toReal/4)
    (h:ℝ)(σ:jwUnitDirections→ℝ)(hσC:Continuous σ)
    (hσ:∀e,σ e∈Ioo α L ∧ jwTwoPiecePotential μ K J γ (c+σ e • e.val)=h)
    (hGrad:∀e,‖fderiv ℝ (jwTwoPiecePotential μ K J γ) (c+σ e • e.val)‖≤(μ K).toReal/(α-r)+4*M*N):
    let G:=jwTwoPiecePotential μ K J γ
    let C:=fun z=>jwCauchy μ K z+jwCauchy μ J z
    let C₁:=fun z=>jwCauchyDeriv μ K z+jwCauchyDeriv μ J z
    let B:ℝ:=(μ K).toReal/(α-r)+4*M*N
    let ρ:=σ∘jwAngleDirection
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
  let ρ:=σ∘jwAngleDirection
  obtain ⟨hρ,hPer,hLev,hPC,hPP,hReg,hRad',hGradient⟩:=
    jw_actual_smooth_nonboundary_of_root μ hK hJ c hr hα hrα hL hD hFarScale hM N
      hInner hMass hFar hGrowth hBudget h σ hσC hσ hGrad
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
    have hh:=hGradient θ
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
  exact ⟨hρ,hPer,hLev,hBound,hPV,hFlux,hEnt,hPlus⟩

end Caloric.Actual
