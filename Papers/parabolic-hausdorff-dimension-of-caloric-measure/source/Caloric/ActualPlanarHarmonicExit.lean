import Caloric.ActualPlanarComplexTransport

/-! Optional exit identity for actual bounded harmonic functions on
arbitrary bounded open planar domains. Inner compact exhaustion uses
true first Brownian exits, not an extra harmonic-measure axiom.
The boundary datum may be arbitrary Borel measurable, and the only
boundary convergence needed is almost everywhere for the actual
exit law of the pole. Source-only until kernel checked. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Complex InnerProductSpace
set_option maxHeartbeats 3000000

/-- Classical harmonic functions continuous on the closure give the
actual exit expectation, first for the bounded ambient extension. -/
theorem planarHarmonic_BCF_exit_le {A:Set (Spatial 2)} (hA:IsOpen A)
    (hB:Bornology.IsBounded A) (f:Spatial 2→ᵇℝ)
    (hH:HarmonicOnNhd (fun z=>f (diskCoordinate.symm z)) (diskCoordinate.symm ⁻¹' A))
    {x:Spatial 2}(hx:x∈A):
    ellipticRealExit A f x≤f x:=by
  obtain ⟨R,hR,hRbound⟩:=hB.exists_pos_norm_lt
  let K:=closedBall (0:Spatial 2) R
  have hAK:A⊆K:=fun y hy=>mem_closedBall.mpr (by
    rw [dist_zero_right]; exact (hRbound y hy).le)
  obtain ⟨Q,hQ⟩:=ellipticContinuousOn_compact_extend (isCompact_closedBall (0:Spatial 2) R)
    (show ContinuousOn (fun y:Spatial 2=>R^2-‖y‖^2) K from
      (continuous_const.sub (continuous_norm.pow 2)).continuousOn)
  have hQn:∀y∈A,0≤Q y:=by
    intro y hy
    rw [hQ y (hAK hy)]
    nlinarith [hRbound y hy,norm_nonneg y]
  by_contra! hContra
  let β:ℝ:=(ellipticRealExit A f x-f x)/(2*(‖Q‖+1))
  have hβ:0<β:=div_pos (sub_pos.mpr hContra) (by positivity)
  let V(y:Spatial 2):ℝ:=f y+β*Q y
  have hVc:Continuous V:=f.continuous.add (continuous_const.mul Q.continuous)
  have hVS:planarStrictSupermean A V:=by
    intro c r hr hCD
    have hC:HarmonicOnNhd (fun z=>f (diskCoordinate.symm z))
        (closedBall (diskCoordinate c) r):=by
      intro z hz
      apply hH
      exact hCD (planarCoordinate_closedBall.mp (by simpa using hz))
    have hMean:ellipticRealExit (ball c r) f c=f c:=by
      have H:=planarClassical_local_mean c hr hC
      simpa [Function.comp_def] using H
    have hF:=ellipticRealExit_integrable (D:=ball c r) isOpen_ball c
      f.continuous.measurable f.norm_coe_le_norm
    have hQInt:=ellipticRealExit_integrable (D:=ball c r) isOpen_ball c
      Q.continuous.measurable Q.norm_coe_le_norm
    have hE:ellipticRealExit (ball c r) V c=f c+β*(Q c-r^2):=by
      unfold ellipticRealExit V
      rw [integral_add hF (hQInt.const_mul β),integral_const_mul]
      change ellipticRealExit (ball c r) f c+β*ellipticRealExit (ball c r) Q c=_
      rw [hMean,planarConcaveDisk_mean Q hQ c hr (hCD.trans hAK)]
    rw [hE]
    unfold V
    nlinarith [mul_pos hβ (sq_pos_of_pos hr)]
  have hVB:ellipticBoundaryLower A f (fun y=>(V y:EReal)):=by
    intro e he ε hε
    have hFnear:∀ᶠy in 𝓝[A] e,f e-ε≤f y:=
      (f.continuous.continuousAt (x:=e)).continuousWithinAt.eventually
        (Ici_mem_nhds (by linarith))
    filter_upwards [hFnear,self_mem_nhdsWithin] with y hy hyA
    exact EReal.coe_le_coe_iff.mpr (by unfold V; linarith [mul_nonneg hβ.le (hQn y hyA)])
  have hVBound:∃L:ℝ,∀y∈A,L≤V y:=by
    refine ⟨-‖f‖,?_⟩
    intro y hy
    have h:=f.norm_coe_le_norm y
    rw [Real.norm_eq_abs,abs_le] at h
    unfold V
    linarith [mul_nonneg hβ.le (hQn y hy)]
  have hP:=planarPerronUpper_le_member
    (planarUpper_strict_candidate hVc.continuousOn hVS hVBound hVB) x
  rw [actual_planar_upper_resolutive hA hB f hx,EReal.coe_le_coe_iff] at hP
  have hQx:=Q.norm_coe_le_norm x
  rw [Real.norm_eq_abs,abs_le] at hQx
  have hβeq:β*(2*(‖Q‖+1))=ellipticRealExit A f x-f x:=by
    unfold β
    field_simp
  have hc:=mul_le_mul_of_nonneg_left hQx.2 hβ.le
  unfold V at hP
  nlinarith [mul_pos hβ (show 0<‖Q‖+2 by positivity)]

theorem planarHarmonic_BCF_exit {A:Set (Spatial 2)} (hA:IsOpen A)
    (hB:Bornology.IsBounded A) (f:Spatial 2→ᵇℝ)
    (hH:HarmonicOnNhd (fun z=>f (diskCoordinate.symm z)) (diskCoordinate.symm ⁻¹' A))
    {x:Spatial 2}(hx:x∈A):ellipticRealExit A f x=f x:=by
  apply le_antisymm (planarHarmonic_BCF_exit_le hA hB f hH hx)
  have hNeg:HarmonicOnNhd (fun z=>(-f:Spatial 2→ᵇℝ) (diskCoordinate.symm z))
      (diskCoordinate.symm ⁻¹' A):=by
    exact hH.neg
  have h:=planarHarmonic_BCF_exit_le hA hB (-f) hNeg hx
  change (∫y,-f y∂harmonicMeasure A x)≤-f x at h
  rw [integral_neg] at h
  exact neg_le_neg_iff.mp h

theorem planarHarmonic_inner_exit {D A:Set (Spatial 2)}(hA:IsOpen A)
    (hB:Bornology.IsBounded A)(hSub:closure A⊆D)
    {u:ℂ→ℝ}(hu:HarmonicOnNhd u (diskCoordinate.symm ⁻¹' D))
    {x:Spatial 2}(hx:x∈A):
    (∫y,u (diskCoordinate y)∂harmonicMeasure A x)=u (diskCoordinate x):=by
  have hc:ContinuousOn (u∘diskCoordinate) (closure A):=
    hu.continuousOn.comp diskCoordinate.continuous.continuousOn
      (fun y hy=>by simpa using hSub hy)
  obtain ⟨F,hF⟩:=ellipticContinuousOn_compact_extend hB.isCompact_closure hc
  have hH:HarmonicOnNhd (fun z=>F (diskCoordinate.symm z)) (diskCoordinate.symm ⁻¹' A):=by
    intro z hz
    have hIn:diskCoordinate.symm z∈A:=hz
    have hE:(fun w=>F (diskCoordinate.symm w))=ᶠ[𝓝 z]u:=by
      filter_upwards [(hA.preimage diskCoordinate.symm.continuous).mem_nhds hz] with w hw
      have hh:=hF (diskCoordinate.symm w) (subset_closure (show diskCoordinate.symm w∈A from hw))
      simpa [Function.comp_def] using hh
    exact (harmonicAt_congr_nhds hE).mpr (hu z (hSub (subset_closure hIn)))
  have hFull:∀ᵐy∂harmonicMeasure A x,y∈frontier A:=ae_iff.mpr (ellipticMeasure_frontier_full hA hx)
  change (∫y,(u∘diskCoordinate) y∂harmonicMeasure A x)=(u∘diskCoordinate) x
  rw [integral_congr_ae (hFull.mono fun y hy=> (hF y hy.1).symm)]
  exact (planarHarmonic_BCF_exit hA hB F hH hx).trans (hF x (subset_closure hx))

theorem ellipticHarmonic_measure_eq_map {n:ℕ}(hn:0<n){D:Set (Spatial n)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D)(x:Spatial n):
    harmonicMeasure D x=Measure.map (harmonicExitPoint D x) (wienerMeasure n):=by
  rw [harmonicMeasure,Measure.restrict_eq_self_of_ae_mem (ellipticExitTime_finite_all hn hD hB x)]

/-- All bounded harmonic functions, even for irregular domains and
measurable boundary data. The a.e. boundary limit is relative to the
actual exit measure for the specified pole. -/
theorem actual_planar_harmonic_exit_integral {D:Set (Spatial 2)}(hD:IsOpen D)
    (hB:Bornology.IsBounded D) {u:ℂ→ℝ}
    (hu:HarmonicOnNhd u (diskCoordinate.symm ⁻¹' D))
    {C:ℝ}(hC:0≤C)(hU:∀y∈D,‖u (diskCoordinate y)‖≤C)
    {x:Spatial 2}(hx:x∈D)(f:Spatial 2→ℝ)(hf:Measurable f)
    (hLim:∀ᵐe∂harmonicMeasure D x,Tendsto (u∘diskCoordinate) (𝓝[D] e) (𝓝 (f e))):
    u (diskCoordinate x)=∫e,f e∂harmonicMeasure D x:=by
  let A:=ellipticInner D
  let U:Spatial 2→ℝ:=D.piecewise (u∘diskCoordinate) (fun _=>0)
  have hUM:Measurable U:=
    ContinuousOn.measurable_piecewise
      (hu.continuousOn.comp diskCoordinate.continuous.continuousOn (fun y hy=>by simpa using hy))
      continuous_const.continuousOn hD.measurableSet
  have hUB:∀y,‖U y‖≤C:=by
    intro y
    by_cases hy:y∈D
    · simpa [U,Set.piecewise,hy] using hU y hy
    · simpa [U,Set.piecewise,hy] using hC
  have hCx:=planarBounded_compl_nonempty hB
  have hX:∀ᶠj in atTop,x∈A j:=by
    obtain ⟨j,hj⟩:=mem_iUnion.mp (show x∈⋃j,A j from by rwa [ellipticInner_union hD hCx])
    exact eventually_atTop.mpr ⟨j,fun k hk=>(ellipticInner_mono D hk) hj⟩
  let X(j:ℕ)(p:SpatialPath 2):=harmonicExitPoint (A j) x p
  let Xlim(p:SpatialPath 2):=harmonicExitPoint D x p
  let P:=wienerMeasure 2
  have hMap(j:ℕ):harmonicMeasure (A j) x=Measure.map (X j) P:=
    ellipticHarmonic_measure_eq_map (by norm_num) (ellipticInner_open D j)
      (hB.subset (ellipticInner_subset D j)) x
  have hMapLim:harmonicMeasure D x=Measure.map Xlim P:=
    ellipticHarmonic_measure_eq_map (by norm_num) hD hB x
  have hEq:∀ᶠj in atTop,(∫p,U (X j p)∂P)=u (diskCoordinate x):=by
    filter_upwards [hX] with j hj
    have hFull:∀ᵐy∂harmonicMeasure (A j) x,y∈frontier (A j):=
      ae_iff.mpr (ellipticMeasure_frontier_full (ellipticInner_open D j) hj)
    have hSame:∀ᵐy∂harmonicMeasure (A j) x,U y=u (diskCoordinate y):=by
      filter_upwards [hFull] with y hy
      simp [U,Set.piecewise,ellipticInner_closure_subset D j hy.1]
    have hInt:=planarHarmonic_inner_exit (ellipticInner_open D j)
      (hB.subset (ellipticInner_subset D j)) (ellipticInner_closure_subset D j) hu hj
    rw [←integral_congr_ae hSame,hMap j,integral_map
      (harmonicExitPoint_measurable (ellipticInner_open D j) x).aemeasurable hUM.aestronglyMeasurable] at hInt
    exact hInt
  have hLimP:∀ᵐp∂P,Tendsto (u∘diskCoordinate) (𝓝[D] (Xlim p)) (𝓝 (f (Xlim p))):=by
    rw [hMapLim] at hLim
    exact ae_of_ae_map (harmonicExitPoint_measurable hD x).aemeasurable hLim
  have hConv:∀ᵐp∂P,Tendsto (fun j=>U (X j p)) atTop (𝓝 (f (Xlim p))):=by
    filter_upwards [hLimP,ellipticExitTime_finite_all (by norm_num) hD hB x,
      wiener_zero_ae (wienerLaw_actual 2)] with p hp ht h0
    have hIn:∀ᶠj in atTop,X j p∈D:=by
      filter_upwards [hX] with j hj
      have hFin:harmonicExitTime (A j) x p≠⊤:=ne_top_of_le_ne_top ht
        (exitTime_mono_domain (harmonicCylinder_open (ellipticInner_open D j))
          (harmonicCylinder_open hD) (fun z h=>ellipticInner_subset D j h) (harmonicPole x) p)
      exact ellipticInner_closure_subset D j (ellipticExitPoint_frontier (ellipticInner_open D j) hj h0 hFin).1
    have hT:Tendsto (fun j=>X j p) atTop (𝓝[D] (Xlim p)):=
      tendsto_nhdsWithin_iff.mpr ⟨ellipticInner_exitPoint_tendsto hD hCx x p ht,hIn⟩
    apply (hp.comp hT).congr'
    filter_upwards [hIn] with j hj
    simp [U,Set.piecewise,hj]
  have hDCT:Tendsto (fun j=>∫p,U (X j p)∂P) atTop (𝓝 (∫p,f (Xlim p)∂P)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>C)
    · intro j
      exact (hUM.comp (harmonicExitPoint_measurable (ellipticInner_open D j) x)).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      exact ae_of_all _ fun p=>hUB (X j p)
    · exact hConv
  rw [hMapLim,integral_map (harmonicExitPoint_measurable hD x).aemeasurable hf.aestronglyMeasurable]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hEq.mono fun _ h=>h.symm)) hDCT

theorem actual_complex_harmonic_exit_integral {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D) {u:ℂ→ℝ} (hu:HarmonicOnNhd u D)
    {C:ℝ}(hC:0≤C)(hU:∀z∈D,‖u z‖≤C)
    {x:ℂ}(hx:x∈D)(f:ℂ→ℝ)(hf:Measurable f)
    (hLim:∀ᵐe∂complexBrownianMeasure D x,Tendsto u (𝓝[D] e) (𝓝 (f e))):
    u x=∫e,f e∂complexBrownianMeasure D x:=by
  let A:=diskCoordinate ⁻¹' D
  let y:=diskCoordinate.symm x
  have hA:IsOpen A:=hD.preimage diskCoordinate.continuous
  have hy:y∈A:=by simpa [A,y] using hx
  have hH:HarmonicOnNhd u (diskCoordinate.symm ⁻¹' A):=by
    intro z hz
    apply hu
    simpa [A] using hz
  have hLimA:∀ᵐe∂harmonicMeasure A y,
      Tendsto (u∘diskCoordinate) (𝓝[A] e) (𝓝 (f (diskCoordinate e))):=by
    have hh:=ae_of_ae_map diskCoordinate.continuous.measurable.aemeasurable hLim
    filter_upwards [hh] with e he
    exact he.comp (diskCoordinate.continuous.continuousWithinAt.tendsto_nhdsWithin (fun _ h=>h))
  have h:=actual_planar_harmonic_exit_integral hA (complexChart_bounded hB)
    hH hC (fun z hz=>hU _ hz) hy (f∘diskCoordinate)
    (hf.comp diskCoordinate.continuous.measurable) hLimA
  rw [complexBrownianMeasure,integral_map diskCoordinate.continuous.measurable.aemeasurable
    hf.aestronglyMeasurable]
  simpa [A,y,Function.comp_def] using h

#print axioms planarHarmonic_BCF_exit
#print axioms planarHarmonic_inner_exit
#print axioms actual_planar_harmonic_exit_integral
#print axioms actual_complex_harmonic_exit_integral
end Caloric.Actual
