import Caloric.ActualJWPhysicalContourOfRoot
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxHeartbeats 2000000

theorem jw_actual_nonboundary_physical_contour (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(hDisj:Disjoint A J)
    (hμ:μ (A∪J)ᶜ=0)(hMin:jwLogEnergy μ=jwLogMinEnergy (A∪J))(hFin:jwLogEnergy μ≠∞)
    (c:ℂ){r α L D M:ℝ}
    (hr:0≤r)(hα:0<α)(hrα:2*r≤α)(hL:α<L)
    (hD:0<D)(hFarScale:L≤D/2)(hM:0≤M)(N:ℕ)
    (hInner:∀a∈A,‖a-c‖≤r)(hMass:0<(μ A).toReal)
    (hFar:∀a∈J,D≤dist a c ∧ dist a c<(2:ℝ)^N*D)
    (hGrowth:∀j<N,(μ.restrict J).real (ball c ((2:ℝ)^(j+1)*D))≤M*((2:ℝ)^(j+1)*D))
    (hLog:4≤Real.log L-Real.log α)(hBudget:(4*M*N)*L≤(μ A).toReal/4):
    ∃Q:JWPhysicalLevelContour μ (A∪J) A c (jwLogEnergy μ).toReal ((μ A).toReal/(α-r)+4*M*N),
      Q.inner=α∧Q.outer=L:=by
  let γ:ℝ:=(jwLogEnergy μ).toReal
  let G:=jwTwoPiecePotential μ A J γ
  let K:=A∪J
  let B:ℝ:=(μ A).toReal/(α-r)+4*M*N
  obtain ⟨h,σ,hσ,hLev,hP,hInj,hGrad⟩:=jw_actual_nonboundary_level μ hA hJ c (γ:=γ)
    hr hα hrα hL hD hFarScale hM N hInner hMass hFar hGrowth hLog hBudget
  obtain ⟨hComp,hConn,hCl,hUp,hFront,hFrontLev,hStrict⟩:=
    jw_actual_nonboundary_star_of_root μ hA hJ c hr hα hrα hL hD hFarScale hM N
      hInner hMass hFar hGrowth hBudget h σ hσ hLev
  obtain ⟨hSmooth,hPer,_,_,_,_,_,_⟩:=
    jw_actual_smooth_nonboundary_of_root μ hA hJ c hr hα hrα hL hD hFarScale hM N
      hInner hMass hFar hGrowth hBudget h σ hσ hLev hGrad
  have hOff(z:ℂ)(hz:‖z-c‖∈Ioo α L):z∉K:=by
    intro h
    rcases h with h|h
    · linarith [hInner z h,hz.1]
    · have hh:= (hFar z h).1
      rw [dist_eq_norm] at hh
      linarith [hz.2]
  have hOff'(e:jwUnitDirections)(t:ℝ)(ht:t∈Ioo α L):c+t • e.val∉K:=by
    apply hOff
    rwa [jwPolar_norm c e (hα.le.trans ht.1.le)]
  have hLevel(e:jwUnitDirections):jwExteriorPotential μ K (c+σ e • e.val)+γ=h:=by
    have he:=jwExteriorPotential_union μ hA hJ hDisj (hOff' e (σ e) (hLev e).1)
    rw [he]
    exact (hLev e).2
  have hh:0≤h:=by
    let e:=jwAngleDirection 0
    rw [←hLevel e]
    exact jw_equilibrium_green_nonnegative (hA.union hJ) μ hμ hMin hFin _ (hOff' e _ (hLev e).1)
  have hB:0<B:=by unfold B;exact add_pos_of_pos_of_nonneg (div_pos hMass (by linarith)) (by positivity)
  have hOutside(x:ℂ)(hx:x∈J):L≤‖x-c‖:=by
    have hD':= (hFar x hx).1
    rw [dist_eq_norm] at hD'
    linarith
  have hStrict'(z:ℂ)(hz:z∉jwStarRegion c σ)(hzB:‖z-c‖<L):h<jwExteriorPotential μ K z+γ:=by
    have hzA:α<‖z-c‖:=by
      by_contra! hn
      exact hz (hCl (by simpa [mem_closedBall,dist_eq_norm] using hn))
    rw [jwExteriorPotential_union μ hA hJ hDisj (hOff z ⟨hzA,hzB⟩)]
    exact hStrict z hz hzB
  have hRad(e:jwUnitDirections)(t:ℝ)(ht:t∈Ioo α L):
      0<((jwCauchy μ A (c+t • e.val)+jwCauchy μ J (c+t • e.val))*e.val).re:=by
    have ho:=hOff' e t ht
    have hl:=jw_actual_nonboundary_radial_lower μ hA hJ c (γ:=γ) hr hα hrα hL hD hFarScale hM N
      hInner hMass hFar hGrowth hBudget e t ht
    rw [jwTwoPiecePotential_derivative_cauchy μ hA hJ γ (fun h=>ho (Or.inl h)) (fun h=>ho (Or.inr h)),mul_comm e.val] at hl
    exact (div_pos hMass (mul_pos (by norm_num) (hα.trans hL))).trans_le hl
  have hGrad'(e:jwUnitDirections):‖jwCauchy μ K (c+σ e • e.val)‖≤B:=by
    have ho:=hOff' e (σ e) (hLev e).1
    have hd:=jwTwoPiecePotential_hasFDerivAt_cauchy μ hA hJ γ (fun h=>ho (Or.inl h)) (fun h=>ho (Or.inr h))
    have he:=hGrad e
    rw [hd.fderiv,jwReForm_norm,←jwCauchy_union μ hA hJ hDisj ho] at he
    exact he
  obtain ⟨Q,hI,hO,_⟩:=jw_physical_contour_of_root μ hA hJ hDisj c γ hα hB hh σ hσ
    (fun e=>(hLev e).1) hLevel (fun x hx=>(hInner x hx).trans (by linarith))
    hOutside hStrict' hSmooth hPer hRad hGrad'
  exact ⟨Q,hI,hO⟩
end Caloric.Actual
