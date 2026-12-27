import Caloric.ActualJWImplicitRoot
import Caloric.ActualJWRadialLevelDifferential
import Caloric.ActualJWExteriorHarmonic

/-! Original JW non-boundary level curve, now with the actual smooth
(periodic) parametrization and explicit radial noncriticality. The
positivity of its angular Cauchy transform follows from the derived
radial derivative bound, not an assumed gradient field. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

theorem jwTwoPiecePotential_harmonicAt (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K J:Set ℂ}(hK:IsCompact K)(hJ:IsCompact J)(γ:ℝ){z:ℂ}
    (hzK:z∉K)(hzJ:z∉J):HarmonicAt (jwTwoPiecePotential μ K J γ) z:=
  ((jwExteriorPotential_harmonicAt μ hK hzK).add
    (jwExteriorPotential_harmonicAt μ hJ hzJ)).add (harmonicAt_const γ)

theorem jwTwoPiecePotential_derivative_cauchy (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K J:Set ℂ}(hK:IsCompact K)(hJ:IsCompact J)(γ:ℝ){z:ℂ}
    (hzK:z∉K)(hzJ:z∉J)(e:ℂ):
    fderiv ℝ (jwTwoPiecePotential μ K J γ) z e=(e*(jwCauchy μ K z+jwCauchy μ J z)).re:=by
  obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK hzK
  obtain ⟨η,hη,hSep'⟩:=jwExterior_compact_separation hJ hzJ
  have hD:HasFDerivAt (jwTwoPiecePotential μ K J γ)
      (jwExteriorPotentialDerivative μ K z+jwExteriorPotentialDerivative μ J z) z:=
    ((jwExteriorPotential_hasFDerivAt μ hK hδ hSep).add
      (jwExteriorPotential_hasFDerivAt μ hJ hη hSep')).add_const γ
  rw [hD.fderiv,ContinuousLinearMap.add_apply,
    jwExteriorPotentialDerivative_cauchy μ hK hδ hSep,
    jwExteriorPotentialDerivative_cauchy μ hJ hη hSep',mul_add,Complex.add_re]

theorem jwActualAnnulus_off_piece (c:ℂ){r α L D:ℝ}(hr:0≤r)(hα:0<α)
    (hrα:2*r≤α)(hD:0<D)(hFarScale:L≤D/2)
    {K J:Set ℂ}(hInner:∀a∈K,‖a-c‖≤r)(hFar:∀a∈J,D≤dist a c)
    {z:ℂ}(hz:z∈jwClosedAnnulus c α L):z∉K ∧ z∉J:=by
  constructor
  · intro h
    linarith [hz.1,hInner z h]
  · intro h
    have hF:=hFar z h
    rw [dist_eq_norm] at hF
    linarith [hz.2]

theorem jw_actual_smooth_nonboundary_level (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K J:Set ℂ}(hK:IsCompact K)(hJ:IsCompact J)(c:ℂ){r α L D M γ:ℝ}
    (hr:0≤r)(hα:0<α)(hrα:2*r≤α)(hL:α<L)
    (hD:0<D)(hFarScale:L≤D/2)(hM:0≤M)(N:ℕ)
    (hInner:∀a∈K,‖a-c‖≤r)(hMass:0<(μ K).toReal)
    (hFar:∀a∈J,D≤dist a c ∧ dist a c<(2:ℝ)^N*D)
    (hGrowth:∀j<N,(μ.restrict J).real (ball c ((2:ℝ)^(j+1)*D))≤M*((2:ℝ)^(j+1)*D))
    (hLog:4≤Real.log L-Real.log α)(hBudget:(4*M*N)*L≤(μ K).toReal/4):
    ∃h:ℝ,∃ρ:ℝ→ℝ,
      ContDiff ℝ 2 ρ ∧ Function.Periodic ρ (2*π) ∧
      (∀θ,ρ θ∈Ioo α L ∧ jwTwoPiecePotential μ K J γ (jwRadialGraph c ρ θ)=h) ∧
      ContDiff ℝ 2 (jwRadialGraph c ρ) ∧ Function.Periodic (jwRadialGraph c ρ) (2*π) ∧
      (∀θ,deriv (jwRadialGraph c ρ) θ≠0) ∧
      (∀θ,(μ K).toReal/(4*L)≤
          ((jwCauchy μ K (jwRadialGraph c ρ θ)+jwCauchy μ J (jwRadialGraph c ρ θ))*
            circleMap 0 1 θ).re) ∧
      (∀θ,‖fderiv ℝ (jwTwoPiecePotential μ K J γ) (jwRadialGraph c ρ θ)‖≤
        (μ K).toReal/(α-r)+4*M*N):=by
  obtain ⟨h,σ,hσC,hσ,hGraphC,hInject,hGrad⟩:=
    jw_actual_nonboundary_level μ hK hJ c hr hα hrα hL hD hFarScale hM N hInner
      hMass hFar hGrowth hLog hBudget
  let G:=jwTwoPiecePotential μ K J γ
  have hAnn(e:jwUnitDirections):c+σ e • e.val∈jwClosedAnnulus c α L:=by
    change α≤‖c+σ e • e.val-c‖ ∧ ‖c+σ e • e.val-c‖≤L
    rw [jwPolar_norm c e (hα.le.trans (hσ e).1.1.le)]
    exact ⟨(hσ e).1.1.le,(hσ e).1.2.le⟩
  have hOff(e:jwUnitDirections):(c+σ e • e.val)∉K ∧ (c+σ e • e.val)∉J:=
    jwActualAnnulus_off_piece c hr hα hrα hD hFarScale hInner
      (fun a ha=>(hFar a ha).1) (hAnn e)
  have hR(e:jwUnitDirections):(μ K).toReal/(4*L)≤fderiv ℝ G (c+σ e • e.val) e.val:=
    jw_actual_nonboundary_radial_lower μ hK hJ c hr hα hrα hL hD hFarScale hM N
      hInner hMass hFar hGrowth hBudget e (σ e) (hσ e).1
  have hPositive(e:jwUnitDirections):0<fderiv ℝ G (c+σ e • e.val) e.val:=
    (div_pos hMass (mul_pos (by norm_num) (hα.trans hL))).trans_le (hR e)
  have hSmooth(e:jwUnitDirections):ContDiffAt ℝ 2 G (c+σ e • e.val):=
    (jwTwoPiecePotential_harmonicAt μ hK hJ γ (hOff e).1 (hOff e).2).1
  obtain ⟨hC,hPer⟩:=jw_smooth_radial_root G c σ hσC (fun e=>(hσ e).2) hSmooth hPositive
  let ρ:=σ∘jwAngleDirection
  have hPos:∀θ,0<ρ θ:=fun θ=>hα.trans (hσ (jwAngleDirection θ)).1.1
  refine ⟨h,ρ,hC,hPer,(fun θ=>hσ (jwAngleDirection θ)),
    jwRadialGraph_contDiff hC,jwRadialGraph_periodic hPer,
    jwRadialGraph_regular hC hPos,?_,fun θ=>hGrad (jwAngleDirection θ)⟩
  intro θ
  let e:=jwAngleDirection θ
  have he:=hR e
  rw [jwTwoPiecePotential_derivative_cauchy μ hK hJ γ (hOff e).1 (hOff e).2,
    mul_comm e.val] at he
  exact he

end Caloric.Actual
