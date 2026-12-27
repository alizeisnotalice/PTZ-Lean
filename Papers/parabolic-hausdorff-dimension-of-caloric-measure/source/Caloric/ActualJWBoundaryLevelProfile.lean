import Caloric.ActualJWDiscBoundaryCollar
import Caloric.ActualJWNonboundaryEntropy
import Caloric.ActualJWStarOfRoot

/-! Positive small regular levels strictly enclosing the physical
circular obstacle. The actual reflected Green has a genuinely
strictly positive radial slope on a uniform collar and vanishes at
the inner circle. This yields genuine smooth positive contours with
the boundary gradient bound O(m/r), without requiring level zero
itself as a cut curve. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

theorem jwStarRegion_inner_closedBall_interior (c:ℂ)(σ:jwUnitDirections→ℝ)
    (hσ:Continuous σ){r:ℝ}(hr:0<r)(hLow:∀e,r<σ e):
    closedBall c r⊆interior (jwStarRegion c σ):=by
  have hLow':∀e,r≤σ e:=fun e=>(hLow e).le
  have hPos:∀e,0<σ e:=fun e=>hr.trans (hLow e)
  intro z hz
  by_cases he:z=c
  · subst z
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds c hr)
      (ball_subset_closedBall.trans (jwStarRegion_closedBall_subset c σ hr hLow')))
  · have hn:‖z-c‖≤r:=by simpa [mem_closedBall,dist_eq_norm] using hz
    exact jwStarRegion_interior_strict c z σ hσ hPos he (hn.trans_lt (hLow _))

theorem jw_actual_equilibrium_disk_level_profile (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(hDisj:Disjoint A J)
    (hμ:μ (A∪J)ᶜ=0)(hMin:jwLogEnergy μ=jwLogMinEnergy (A∪J))(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈A∪J,∀a∈A∪J,‖x-a‖≤1)
    (c:ℂ){r D:ℝ}(hr:0<r)(hD:3*r<D)
    (hAeq:A=closedBall c r)(hFar:∀a∈J,D≤‖a-c‖)(hMass:0<(μ A).toReal):
    let G:=fun z=>jwExteriorPotential μ (A∪J) z+(jwLogEnergy μ).toReal
    let C:=fun z=>jwCauchy μ A z+jwCauchy μ J z
    let b:=2*((3:ℝ)^64*(μ A).toReal/r)
    ∃d>0,d≤r/4 ∧ ∃h>0,∃σ:jwUnitDirections→ℝ,
      let P:=jwStarRegion c σ
      let ρ:=σ∘jwAngleDirection
      Continuous σ ∧ (∀e,σ e∈Ioo r (r+d) ∧ G (c+σ e • e.val)=h) ∧
      IsCompact P ∧ IsConnected P ∧ closedBall c r⊆interior P ∧ P⊆closedBall c (r+d) ∧
      frontier P=Set.range (fun e=>c+σ e • e.val) ∧
      (∀z∈frontier P,G z=h) ∧
      (∀z∉P,‖z-c‖<r+d→h<G z) ∧
      ContDiff ℝ 2 ρ ∧ Function.Periodic ρ (2*π) ∧
      (∀θ,ρ θ∈Ioo r (r+d) ∧ G (jwRadialGraph c ρ θ)=h) ∧
      (∀e:jwUnitDirections,∀t∈Ioo r (r+d),
        0<(C (c+t • e.val)*e.val).re ∧ ‖C (c+t • e.val)‖≤b):=by
  let K:=A∪J
  let γ:ℝ:=(jwLogEnergy μ).toReal
  let G:=fun z=>jwExteriorPotential μ K z+γ
  let V:=jwDiscReflectedGreen μ A J c r
  let C:=fun z=>jwCauchy μ A z+jwCauchy μ J z
  let b:=2*((3:ℝ)^64*(μ A).toReal/r)
  let a:=((μ A).toReal/(3:ℝ)^64/r)/2
  have ha:0<a:=by unfold a;positivity
  obtain ⟨d,hd,hdR,hCollar⟩:=jw_actual_equilibrium_disc_uniform_collar μ hA hJ hDisj
    hμ hMin hFin hDiam c hr hD hAeq hFar hMass
  let h:ℝ:=((μ A).toReal/(3:ℝ)^64)*(Real.log (r+d)-Real.log r)/2
  have hh:0<h:=by unfold h;exact half_pos (mul_pos (by positivity) (sub_pos.mpr (Real.log_lt_log hr (by linarith))))
  have hd2:r+d<2*r:=by linarith only [hr,hdR]
  have hVC:=jwDiscReflectedGreen_contDiffOn_collar μ hJ c hr (by linarith:2*r<D) hFar (A:=A)
  have hAnn:∀z∈jwClosedAnnulus c r (r+d),z∈jwAnnulus c (r/2) (2*r):=by
    intro z hz
    exact (jwAnnulus_mem c z _ _).mpr ⟨by linarith only [hr,hz.1],hz.2.trans_lt hd2⟩
  have hCont:ContinuousOn V (jwClosedAnnulus c r (r+d)):=hVC.continuousOn.mono hAnn
  have hMono(e:jwUnitDirections):StrictMonoOn (fun t:ℝ=>V (c+t • e.val)) (Icc r (r+d)):=by
    have hMem:∀t∈Icc r (r+d),c+t • e.val∈jwClosedAnnulus c r (r+d):=by
      intro t ht
      change r≤‖c+t • e.val-c‖ ∧ ‖c+t • e.val-c‖≤r+d
      rwa [jwPolar_norm c e (hr.le.trans ht.1)]
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact hCont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hMem
    · intro t ht
      have ht':t∈Ioo r (r+d):=by simpa [interior_Icc] using ht
      have hc:ContDiffAt ℝ 2 V (c+t • e.val):=
        hVC.contDiffAt ((jwAnnulus_open c (r/2) (2*r)).mem_nhds
          (hAnn _ (hMem t (Ioo_subset_Icc_self ht'))))
      have hP:HasDerivAt (fun t:ℝ=>c+t • e.val) e.val t:=by
        simpa using ((hasDerivAt_id t).smul_const e.val).const_add c
      have hFD:HasFDerivAt V (fderiv ℝ V (c+t • e.val)) (c+t • e.val):=
        (hc.differentiableAt (by norm_num)).hasFDerivAt
      have hF:HasDerivAt (fun t:ℝ=>V (c+t • e.val)) (fderiv ℝ V (c+t • e.val) e.val) t:=by
        change HasDerivAt (V∘(fun t:ℝ=>c+t • e.val)) _ _
        exact hFD.comp_hasDerivAt t hP
      rw [hF.deriv]
      exact ha.trans_le (hCollar e t (Ioo_subset_Icc_self ht')).1
  have hRef:∀z∈jwAnnulus c r (3*r),G z=V z:=
    jw_actual_equilibrium_disc_reflection μ hA hJ hDisj hμ hMin hFin hDiam c hr hD hAeq hFar
  have hLow:∀z,‖z-c‖=r→V z<h:=fun z hz=>by
    change jwDiscReflectedGreen μ A J c r z<h
    rw [jwDiscReflectedGreen_boundary_zero μ A J c hr hz];exact hh
  have hUp:∀z,‖z-c‖=r+d→h<V z:=by
    intro z hz
    have hMem:z∈jwAnnulus c r (2*r):=(jwAnnulus_mem c z _ _).mpr
      (by rw [hz];exact ⟨by linarith,hd2⟩)
    have hB:=(jw_actual_equilibrium_disc_annular_log_bounds μ hA hJ hDisj hμ hMin hFin
      hDiam c hr hD hAeq hFar hMass z hMem).1
    rw [hz] at hB
    have he:2*h=((μ A).toReal/(3:ℝ)^64)*(Real.log (r+d)-Real.log r):=by unfold h;ring
    rw [←he] at hB
    linarith only [hh,hB]
  obtain ⟨σ,hσ,hLev,hGraph,hInject⟩:=jw_level_radial_graph V c hr (by linarith:r<r+d)
    hCont hMono ⟨hLow,hUp⟩
  let P:=jwStarRegion c σ
  let ρ:=σ∘jwAngleDirection
  have hPos(e:jwUnitDirections):0<σ e:=hr.trans (hLev e).1.1
  have hLevG(e:jwUnitDirections):σ e∈Ioo r (r+d) ∧ G (c+σ e • e.val)=h:=by
    refine ⟨(hLev e).1,?_⟩
    have hn:=jwPolar_norm c e (hPos e).le
    rw [hRef _ ((jwAnnulus_mem c _ _ _).mpr (by rw [hn];exact
      ⟨(hLev e).1.1,(hLev e).1.2.trans (by linarith: r+d<3*r)⟩))]
    exact (hLev e).2
  have hFront:=jwStarRegion_frontier_eq c σ hσ hr (fun e=>(hLev e).1.1.le)
  have hInnerP:closedBall c r⊆interior P:=
    jwStarRegion_inner_closedBall_interior c σ hσ hr (fun e=>(hLev e).1.1)
  have hSmo(e:jwUnitDirections):ContDiffAt ℝ 2 V (c+σ e • e.val):=by
    have hMem:c+σ e • e.val∈jwClosedAnnulus c r (r+d):=by
      change r≤‖c+σ e • e.val-c‖ ∧ ‖c+σ e • e.val-c‖≤r+d
      rw [jwPolar_norm c e (hPos e).le]
      exact ⟨(hLev e).1.1.le,(hLev e).1.2.le⟩
    exact hVC.contDiffAt ((jwAnnulus_open c (r/2) (2*r)).mem_nhds (hAnn _ hMem))
  obtain ⟨hρ,hPer⟩:=jw_smooth_radial_root V c σ hσ (fun e=>(hLev e).2) hSmo
    (fun e=>ha.trans_le (hCollar e (σ e) (Ioo_subset_Icc_self (hLev e).1)).1)
  refine ⟨d,hd,hdR,h,hh,σ,hσ,hLevG,jwStarRegion_compact c σ hσ,jwStarRegion_connected c σ,
    hInnerP,jwStarRegion_subset_closedBall c σ (fun e=>(hPos e).le) (fun e=>(hLev e).1.2.le),
    hFront,?_,?_,hρ,hPer,(fun θ=>hLevG (jwAngleDirection θ)),?_⟩
  · intro z hz
    rw [hFront] at hz
    obtain ⟨e,rfl⟩:=hz
    exact (hLevG e).2
  · intro z hz hzR
    have hzNe:z≠c:=fun he=>hz (interior_subset (hInnerP (by simp [he,hr.le])))
    have hZR:r<‖z-c‖:=by
      by_contra! hn
      exact hz (interior_subset (hInnerP (by simpa [mem_closedBall,dist_eq_norm] using hn)))
    let e:=jwUnitFromCenter c z
    have ht:σ e<‖z-c‖:=lt_of_not_ge (fun hn=>hz
      ((jwStarRegion_mem_noncenter c z σ hPos hzNe).mpr hn))
    have hM:=hMono e (Ioo_subset_Icc_self (hLev e).1) (Ioo_subset_Icc_self ⟨hZR,hzR⟩) ht
    change V (c+σ e • e.val)<V (c+‖z-c‖ • e.val) at hM
    have hA':V (c+σ e • e.val)=h:=(hLev e).2
    have hzEq:c+‖z-c‖ • e.val=z:=(jwUnitFromCenter_reconstruct hzNe).symm
    rw [hA',hzEq] at hM
    change h<G z
    rw [hRef z ((jwAnnulus_mem c z _ _).mpr ⟨hZR,hzR.trans (by linarith:r+d<3*r)⟩)]
    exact hM
  · intro e t ht
    let z:=c+t • e.val
    have hn:‖z-c‖=t:=jwPolar_norm c e (hr.le.trans ht.1.le)
    have hMem:z∈jwAnnulus c r (3*r):=(jwAnnulus_mem c _ _ _).mpr
      (by rw [hn];exact ⟨ht.1,ht.2.trans (by linarith:r+d<3*r)⟩)
    have hEv:G=ᶠ[𝓝 z]V:=(show ∀ᶠw in 𝓝 z,w∈jwAnnulus c r (3*r) from (jwAnnulus_open c r (3*r)).mem_nhds hMem).mono hRef
    have hOffA:z∉A:=by intro h;rw [hAeq,mem_closedBall,dist_eq_norm,hn] at h;exact ht.1.not_ge h
    have hOffJ:z∉J:=by intro h;have hF:=hFar z h;rw [hn] at hF;linarith [ht.2,hd2,hD]
    have hSplit:(jwTwoPiecePotential μ A J γ)=ᶠ[𝓝 z]G:=by
      filter_upwards [(jwAnnulus_open c r (3*r)).mem_nhds hMem] with w hw
      have hw':=(jwAnnulus_mem c w _ _).mp hw
      have hOff:w∉K:=by
        intro he
        rcases he with heA|heJ
        · rw [hAeq,mem_closedBall,dist_eq_norm] at heA
          exact hw'.1.not_ge heA
        · linarith only [hFar w heJ,hw'.2,hD]
      unfold jwTwoPiecePotential G
      rw [jwExteriorPotential_union μ hA hJ hDisj hOff]
    have hFD:=jwTwoPiecePotential_hasFDerivAt_cauchy μ hA hJ γ hOffA hOffJ
    have hFD':HasFDerivAt V (jwReForm (C z)) z:=
      hFD.congr_of_eventuallyEq (hSplit.trans hEv).symm
    obtain ⟨hRad,hGrad⟩:=hCollar e t (Ioo_subset_Icc_self ht)
    change a≤fderiv ℝ V z e.val at hRad
    change ‖fderiv ℝ V z‖≤b at hGrad
    rw [hFD'.fderiv,jwReForm_apply,mul_comm e.val] at hRad
    rw [hFD'.fderiv,jwReForm_norm] at hGrad
    exact ⟨ha.trans_le hRad,hGrad⟩

end Caloric.Actual
