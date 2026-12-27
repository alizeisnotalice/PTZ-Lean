import Caloric.ActualJWStarRegion
import Caloric.ActualJWRadialLevelDifferential
import Caloric.ActualJWSmoothNonboundaryLevel

/-! Genuine plateau carrier receiver for the local nonboundary
branch. The actual Green potential equals the selected height on
the full topological frontier. The entire exterior collar of the
plateau is strictly above that height, by the actual quantitative
radial derivative. No fictitious lower trace or graph region. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

set_option maxHeartbeats 1200000 in
theorem jw_actual_nonboundary_star_carrier (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K J:Set ℂ}(hK:IsCompact K)(hJ:IsCompact J)(c:ℂ){r α L D M γ:ℝ}
    (hr:0≤r)(hα:0<α)(hrα:2*r≤α)(hL:α<L)
    (hD:0<D)(hFarScale:L≤D/2)(hM:0≤M)(N:ℕ)
    (hInner:∀a∈K,‖a-c‖≤r)(hMass:0<(μ K).toReal)
    (hFar:∀a∈J,D≤dist a c ∧ dist a c<(2:ℝ)^N*D)
    (hGrowth:∀j<N,(μ.restrict J).real (ball c ((2:ℝ)^(j+1)*D))≤M*((2:ℝ)^(j+1)*D))
    (hLog:4≤Real.log L-Real.log α)(hBudget:(4*M*N)*L≤(μ K).toReal/4):
    ∃h:ℝ,∃σ:jwUnitDirections→ℝ,
      let A:=jwStarRegion c σ
      Continuous σ ∧
      (∀e,σ e∈Ioo α L ∧ jwTwoPiecePotential μ K J γ (c+σ e • e.val)=h) ∧
      IsCompact A ∧ IsConnected A ∧ closedBall c α⊆A ∧ A⊆closedBall c L ∧
      frontier A=Set.range (fun e=>c+σ e • e.val) ∧
      (∀z∈frontier A,jwTwoPiecePotential μ K J γ z=h) ∧
      (∀z∉A,‖z-c‖<L→h<jwTwoPiecePotential μ K J γ z):=by
  obtain ⟨h,σ,hσ,hLev,hGraph,hInject,hGrad⟩:=
    jw_actual_nonboundary_level μ hK hJ c hr hα hrα hL hD hFarScale hM N hInner
      hMass hFar hGrowth hLog hBudget
  let A:=jwStarRegion c σ
  let G:=jwTwoPiecePotential μ K J γ
  have hLow:∀e,α≤σ e:=fun e=>(hLev e).1.1.le
  have hUp:∀e,σ e≤L:=fun e=>(hLev e).1.2.le
  have hPos:∀e,0<σ e:=fun e=>hα.trans (hLev e).1.1
  have hClosed:=jwStarRegion_closedBall_subset c σ hα hLow
  have hFront:=jwStarRegion_frontier_eq c σ hσ hα hLow
  refine ⟨h,σ,hσ,hLev,jwStarRegion_compact c σ hσ,jwStarRegion_connected c σ,
    hClosed,jwStarRegion_subset_closedBall c σ (fun e=>(hPos e).le) hUp,hFront,?_,?_⟩
  · intro z hz
    rw [hFront] at hz
    obtain ⟨e,rfl⟩:=hz
    exact (hLev e).2
  · intro z hz hzL
    have hzNe:z≠c:=by
      intro he
      exact hz (by simpa [he] using jwStarRegion_center c σ)
    have hzR:α<‖z-c‖:=by
      by_contra! hh
      exact hz (hClosed (by simpa [mem_closedBall,dist_eq_norm] using hh))
    let e:=jwUnitFromCenter c z
    have hRad:σ e<‖z-c‖:=lt_of_not_ge (fun h=>
      hz ((jwStarRegion_mem_noncenter c z σ hPos hzNe).mpr h))
    let F:ℝ→ℝ:=fun t=>G (c+t • e.val)
    have hCont:ContinuousOn F (Icc α L):=by
      intro t ht
      let w:=c+t • e.val
      have hN:‖w-c‖=t:=jwPolar_norm c e (hα.le.trans ht.1)
      have hK':w∉K:=by
        intro ha
        linarith [hInner w ha,ht.1]
      have hJ':w∉J:=by
        intro ha
        have hh: D≤‖w-c‖:=by simpa [dist_eq_norm] using (hFar w ha).1
        linarith [ht.2]
      have hGC:ContinuousAt G w:=(jwTwoPiecePotential_harmonicAt μ hK hJ γ hK' hJ').1.continuousAt
      have hPath:Continuous (fun t:ℝ=>c+t • e.val):=continuous_const.add (continuous_id.smul continuous_const)
      have hPAt:ContinuousAt (fun t:ℝ=>c+t • e.val) t:=hPath.continuousAt
      have hComp:ContinuousAt F t:=ContinuousAt.comp (f:=fun t:ℝ=>c+t • e.val) (g:=G) hGC hPAt
      exact hComp.continuousWithinAt
    have hMono:StrictMonoOn F (Icc α L):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hCont
      intro t ht
      have ht':t∈Ioo α L:=by simpa [interior_Icc] using ht
      have hDeriv:=jw_actual_nonboundary_radial_lower μ hK hJ c (γ:=γ) hr hα hrα hL hD hFarScale hM N
        hInner hMass hFar hGrowth hBudget e t ht'
      let w:=c+t • e.val
      have hN:‖w-c‖=t:=jwPolar_norm c e (hα.le.trans ht'.1.le)
      have hK':w∉K:=by
        intro ha
        linarith [hInner w ha,ht'.1]
      have hJ':w∉J:=by
        intro ha
        have hh:D≤‖w-c‖:=by simpa [dist_eq_norm] using (hFar w ha).1
        linarith [ht'.2]
      have hGC:DifferentiableAt ℝ G w:=
        (jwTwoPiecePotential_harmonicAt μ hK hJ γ hK' hJ').1.differentiableAt (by norm_num)
      have hP:HasDerivAt (fun t:ℝ=>c+t • e.val) e.val t:=by
        simpa using ((hasDerivAt_id t).smul_const e.val).const_add c
      have hFG:HasFDerivAt G (fderiv ℝ G (c+t • e.val)) (c+t • e.val):=hGC.hasFDerivAt
      have hFD:HasDerivAt F (fderiv ℝ G w e.val) t:=by
        change HasDerivAt (G∘(fun t:ℝ=>c+t • e.val)) (fderiv ℝ G (c+t • e.val) e.val) t
        exact hFG.comp_hasDerivAt t hP
      rw [hFD.deriv]
      exact (div_pos hMass (mul_pos (by norm_num) (hα.trans hL) )).trans_le hDeriv
    have hM:=hMono (Ioo_subset_Icc_self (hLev e).1) (Ioo_subset_Icc_self ⟨hzR,hzL⟩) hRad
    change G (c+σ e • e.val)<G (c+‖z-c‖ • e.val) at hM
    have heq:G (c+σ e • e.val)=h:=(hLev e).2
    have hzEq:c+‖z-c‖ • e.val=z:=(jwUnitFromCenter_reconstruct hzNe).symm
    rw [heq,hzEq] at hM
    exact hM

end Caloric.Actual
