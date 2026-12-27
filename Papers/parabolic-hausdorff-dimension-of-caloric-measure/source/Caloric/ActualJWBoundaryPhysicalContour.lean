import Caloric.ActualJWPhysicalContourOfRoot
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem jw_actual_boundary_physical_contour (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(hDisj:Disjoint A J)
    (hμ:μ (A∪J)ᶜ=0)(hMin:jwLogEnergy μ=jwLogMinEnergy (A∪J))(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈A∪J,∀a∈A∪J,‖x-a‖≤1)
    (c:ℂ){r D:ℝ}(hr:0<r)(hD:3*r<D)
    (hAeq:A=closedBall c r)(hFar:∀a∈J,D≤‖a-c‖)(hMass:0<(μ A).toReal):
    ∃Q:JWPhysicalLevelContour μ (A∪J) A c (jwLogEnergy μ).toReal (2*(3:ℝ)^64*(μ A).toReal/r),
      Q.inner=r ∧ Q.outer≤5*r/4:=by
  obtain ⟨d,hd,hdR,h,hh,σ,hσ,hLev,hComp,hConn,hInner,hUp,hFront,hFrontLev,hStrict,hSmooth,hPer,hCircle,hRad⟩:=
    jw_actual_equilibrium_disk_level_profile μ hA hJ hDisj hμ hMin hFin hDiam c hr hD hAeq hFar hMass
  let B:ℝ:=2*(3:ℝ)^64*(μ A).toReal/r
  have hB:0<B:=by unfold B;positivity
  have hIn(x:ℂ)(hx:x∈A):‖x-c‖≤r:=by rw [hAeq,mem_closedBall,dist_eq_norm] at hx;exact hx
  have hOut(x:ℂ)(hx:x∈J):r+d≤‖x-c‖:=by linarith [hFar x hx]
  have hGrad(e:jwUnitDirections):‖jwCauchy μ (A∪J) (c+σ e • e.val)‖≤B:=by
    have hn:=jwPolar_norm c e (hr.le.trans (hLev e).1.1.le)
    have ho:c+σ e • e.val∉A∪J:=by
      intro hx
      rcases hx with hx|hx
      · have hs:=hIn _ hx
        rw [hn] at hs
        exact (hLev e).1.1.not_ge hs
      · have hs:=hOut _ hx
        rw [hn] at hs
        exact (hLev e).1.2.not_ge hs
    rw [jwCauchy_union μ hA hJ hDisj ho]
    have hu:=(hRad e (σ e) (hLev e).1).2
    exact hu.trans_eq (by unfold B;ring)
  obtain ⟨Q,hI,hO,_⟩:=jw_physical_contour_of_root μ hA hJ hDisj c (jwLogEnergy μ).toReal
    hr hB hh.le σ hσ (fun e=>(hLev e).1) (fun e=>(hLev e).2) hIn hOut hStrict hSmooth hPer
    (fun e t ht=>(hRad e t ht).1) hGrad
  exact ⟨Q,hI,by rw [hO];linarith⟩
end Caloric.Actual
