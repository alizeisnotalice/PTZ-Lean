import Caloric.ActualPlanarPerronOrder

/-! Actual classical upper Perron candidates at an arbitrary pole:
continuous strict-supermean functions with correct boundary liminf,
within arbitrary positive error of the true Brownian exit integral.
Convex difference/inner stopping + smooth extension, no exceptional
set, no assumed Kellogg or resolutivity. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical RealInnerProductSpace
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real
set_option maxHeartbeats 4500000

theorem planarDisk_quadratic_mean (c:Spatial 2){r:ℝ}(hr:0<r):
    ellipticRealExit (ball c r) (fun y=>‖y‖^2) c=‖c‖^2+r^2:=by
  let μ:=harmonicMeasure (ball c r) c
  letI:IsProbabilityMeasure μ:=ellipticMeasure_probability_all (by norm_num)
    isOpen_ball isBounded_ball c
  have hFull:∀ᵐy∂μ,y∈sphere c r:=by
    have H:=ellipticMeasure_frontier_full isOpen_ball (show c∈ball c r by simp [hr])
    rw [frontier_ball _ hr.ne'] at H
    exact ae_iff.mpr H
  have hBound:∀ᵐy∂μ,‖y‖≤‖c‖+r:=by
    filter_upwards [hFull] with y hy
    have he:‖y-c‖=r:=by simpa [mem_sphere,dist_eq_norm] using hy
    calc ‖y‖=‖y-c+c‖:=by rw [sub_add_cancel]
         _≤‖y-c‖+‖c‖:=norm_add_le _ _
         _=_:=by rw [he,add_comm]
  have hI:Integrable (fun y:Spatial 2=>y) μ:=
    Integrable.of_bound measurable_id.aestronglyMeasurable _ hBound
  have hC:(ball c r)ᶜ.Nonempty:=by
    obtain ⟨y,hy⟩: (sphere c r).Nonempty:=NormedSpace.sphere_nonempty.mpr hr.le
    exact ⟨y,fun h=>(mem_ball.mp h).not_ge (mem_sphere.mp hy).ge⟩
  have hMean:(∫y:Spatial 2,y∂μ)=c:=
    ellipticExit_barycenter (by norm_num) isOpen_ball hC isBounded_ball
      (show c∈ball c r by simp [hr])
  have hEq:∀ᵐy∂μ,‖y‖^2=2*⟪c,y⟫ - ‖c‖^2+r^2:=by
    filter_upwards [hFull] with y hy
    have he:‖y-c‖=r:=by simpa [mem_sphere,dist_eq_norm] using hy
    have hs:=norm_sub_sq_real y c
    rw [he,real_inner_comm] at hs
    linarith
  have hJ:Integrable (fun y:Spatial 2=>2*⟪c,y⟫) μ:=(hI.const_inner c).const_mul _
  have hJs:Integrable (fun y:Spatial 2=>2*⟪c,y⟫-‖c‖^2) μ:=hJ.sub (integrable_const _)
  rw [ellipticRealExit,integral_congr_ae hEq,integral_add hJs
    (integrable_const _),integral_sub hJ (integrable_const _),integral_const_mul,
    integral_inner hI c,hMean,real_inner_self_eq_norm_sq]
  simp [Measure.real,measure_univ]
  ring

/-- On a fixed large closed ball use the bounded continuous extension
of R²-|x|². Its exact mean on each contained disk loses r². -/
theorem planarConcaveDisk_mean {K:Set (Spatial 2)}{R:ℝ}
    (Q:Spatial 2→ᵇℝ)(hQ:∀y∈K,Q y=R^2-‖y‖^2)
    (c:Spatial 2){r:ℝ}(hr:0<r)(hK:closedBall c r⊆K):
    ellipticRealExit (ball c r) Q c=Q c-r^2:=by
  let μ:=harmonicMeasure (ball c r) c
  letI:IsProbabilityMeasure μ:=ellipticMeasure_probability_all (by norm_num)
    isOpen_ball isBounded_ball c
  have hFull:∀ᵐy∂μ,y∈sphere c r:=by
    have H:=ellipticMeasure_frontier_full isOpen_ball (show c∈ball c r by simp [hr])
    rw [frontier_ball _ hr.ne'] at H
    exact ae_iff.mpr H
  have hI:Integrable (fun y:Spatial 2=>‖y‖^2) μ:=by
    apply Integrable.of_bound (continuous_norm.pow 2).measurable.aestronglyMeasurable ((‖c‖+r)^2)
    filter_upwards [hFull] with y hy
    have he:‖y-c‖=r:=by simpa [mem_sphere,dist_eq_norm] using hy
    have hh:‖y‖≤‖c‖+r:=by
      have H:=norm_add_le (y-c) c
      rw [sub_add_cancel,he,add_comm] at H
      exact H
    change ‖‖y‖^2‖≤(‖c‖+r)^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg y) hh 2
  rw [ellipticRealExit,integral_congr_ae (hFull.mono fun y hy=>hQ y (hK (sphere_subset_closedBall hy))),
    integral_sub (integrable_const _) hI,integral_const,Measure.real,measure_univ,
    ENNReal.toReal_one,one_smul,
    show (∫y:Spatial 2,‖y‖^2∂μ)=‖c‖^2+r^2 from planarDisk_quadratic_mean c hr,
    hQ c (hK (by simp [hr.le]))]
  ring

theorem planarUpper_candidate_approx {D:Set (Spatial 2)}
    (hD:IsOpen D)(hC:Dᶜ.Nonempty)(hB:Bornology.IsBounded D)
    (f:Spatial 2→ᵇℝ){x:Spatial 2}(hx:x∈D){η:ℝ}(hη:0<η):
    ∃V:Spatial 2→ℝ,ContinuousOn V D∧planarStrictSupermean D V∧
      (∃M:ℝ,∀y,‖V y‖≤M)∧
      ellipticBoundaryLower D f (fun y=>(V y:EReal))∧
      V x≤ellipticRealExit D f x+η:=by
  obtain ⟨R0,hR0,hRB⟩:=hB.closure.exists_pos_norm_lt
  let R:=R0+2
  have hR:0<R:=by unfold R;positivity
  let K:=closedBall (0:Spatial 2) R
  have hK:IsCompact K:=isCompact_closedBall _ _
  have hSub:closure D⊆K:=by
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    exact (hRB y hy).le.trans (by unfold R;linarith)
  have hDK:D⊆K:=subset_closure.trans hSub
  have hKC:Convex ℝ K:=convex_closedBall _ _
  have hKN:K.Nonempty:=⟨0,by simp [K,hR.le]⟩
  let α:=η/16
  have hα:0<α:=by unfold α;positivity
  obtain ⟨g,h,hgv,hhv,hApprox⟩:=ellipticDCApprox hK hKC hKN f hα
  let U:=ellipticRealExit D g
  have hUm:Measurable U:=ellipticRealExit_measurable hD g.continuous.measurable
  have hUb:∀y,‖U y‖≤‖g‖:=fun y=>ellipticRealExit_norm_le (by norm_num) hD hB y g.norm_coe_le_norm
  have hUc:ContinuousOn U D:=ellipticExitTest_continuousOn (by norm_num) hD hC hB g
  have hUge:∀y,g y≤U y:=ellipticRealExit_convex_ge_all (by norm_num) hD hC hB
    hK.isClosed hSub g hgv
  have hXt:0 < infDist x Dᶜ:=(hD.isClosed_compl.notMem_iff_infDist_pos hC).mp (by simpa using hx)
  have hEvA:∀ᶠj in atTop,x∈ellipticInner D j:=interiorScale_tendsto.eventually_lt_const hXt
  have hEvH:∀ᶠj in atTop,‖ellipticRealExit (ellipticInner D j) h x-
      ellipticRealExit D h x‖<α:=by
    have H:=ellipticInner_exitTest_tendsto (by norm_num) hD hC hB x h
    exact (Metric.tendsto_atTop.mp H α hα |> fun ⟨N,hN⟩=>
      (eventually_ge_atTop N).mono fun j hj=> by simpa [dist_eq_norm,ellipticRealExit] using hN j hj)
  obtain ⟨j,hjA,hjH⟩:∃j,x∈ellipticInner D j∧
      ‖ellipticRealExit (ellipticInner D j) h x-ellipticRealExit D h x‖<α:=
    (hEvA.and hEvH).exists
  let A:=ellipticInner D j
  have hA:IsOpen A:=ellipticInner_open D j
  have hAB:Bornology.IsBounded A:=hB.subset (ellipticInner_subset D j)
  have hAK:closure A⊆K:=(ellipticInner_closure_subset D j).trans hDK
  have hAc:Aᶜ.Nonempty:=hC.mono (compl_subset_compl.mpr (ellipticInner_subset D j))
  let H:=ellipticRealExit A h
  have hHm:Measurable H:=ellipticRealExit_measurable hA h.continuous.measurable
  have hHb:∀y,‖H y‖≤‖h‖:=fun y=>ellipticRealExit_norm_le (by norm_num) hA hAB y h.norm_coe_le_norm
  have hHc:ContinuousOn H A:=ellipticExitTest_continuousOn (by norm_num) hA hAc hAB h
  have hHAt:ContinuousAt H x:=(hHc x hjA).continuousAt (hA.mem_nhds hjA)
  obtain ⟨δx,hδx,hModx⟩:=Metric.continuousAt_iff.mp hHAt α hα
  have hUnif:=hK.uniformContinuousOn_of_continuous h.continuous.continuousOn
  obtain ⟨δ,hδ,hMod⟩:=Metric.uniformContinuousOn_iff.mp hUnif α hα
  let s:=min (min (1/2) (interiorScale j/4)) (min (δ/2) (δx/2))
  have hs:0<s:=by unfold s;positivity [interiorScale_pos j]
  have hs1:s≤1/2:=(min_le_left _ _).trans (min_le_left _ _)
  have hs2:s ≤ interiorScale j/4:=(min_le_left _ _).trans (min_le_right _ _)
  have hs3:s≤δ/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hs4:s≤δx/2:=(min_le_right _ _).trans (min_le_right _ _)
  let S:=ellipticSmooth hs H
  have hSc:Continuous S:=ellipticSmooth_continuous hs hHm hHb
  have hSb:∀y,‖S y‖≤‖h‖:=ellipticSmooth_norm_le hs hHm hHb
  have hSx:‖S x-H x‖≤α:=ellipticSmooth_local_error hs hHm hHb x (H x) α hα.le
    (fun y hy=>by
      have hD':dist (x-y) x<δx:=by
        rw [dist_eq_norm,sub_sub_cancel_left,norm_neg]
        exact hy.trans_le (hs4.trans (by linarith))
      simpa [dist_eq_norm] using (hModx hD').le)
  have hShiftK:∀y∈D,∀v,‖v‖<s→y-v∈K:=by
    intro y hy v hv
    rw [mem_closedBall,dist_zero_right]
    have H0:=hRB y (subset_closure hy)
    exact (norm_sub_le y v).trans (by unfold R;linarith [hv.trans_le hs1])
  have hSmean:∀c:Spatial 2,∀r>0,closedBall c r⊆D→
      S c≤ellipticRealExit (ball c r) S c:=by
    intro c r hr hCD
    apply ellipticSmooth_disk_submean hs hHm hHb c hr
    intro v hv
    have hBK:closure (ball (c-v) r)⊆K:=by
      rw [closure_ball _ hr.ne']
      intro y hy
      have hIn:y+v∈closedBall c r:=by
        rw [mem_closedBall,dist_eq_norm] at hy ⊢
        have he:y+v-c=y-(c-v):=by abel
        rwa [he]
      have hEq:y+v-v=y:=add_sub_cancel_right y v
      exact hEq ▸ hShiftK (y+v) (hCD hIn) v hv
    have hBc:(ball (c-v) r)ᶜ.Nonempty:=by
      obtain ⟨y,hy⟩: (sphere (c-v) r).Nonempty:=NormedSpace.sphere_nonempty.mpr hr.le
      exact ⟨y,fun h=>(mem_ball.mp h).not_ge (mem_sphere.mp hy).ge⟩
    exact ellipticConvexExit_submean (by norm_num) hA isOpen_ball hAc hBc hAB isBounded_ball
      hK.isClosed hAK hBK h hhv (c-v)
  have hUmean:∀c:Spatial 2,∀r>0,closedBall c r⊆D→
      ellipticRealExit (ball c r) U c=U c:=by
    intro c r hr hCD
    exact ellipticRealExit_nested isOpen_ball hD
      (hC.mono (compl_subset_compl.mpr (ball_subset_closedBall.trans hCD)))
      (ball_subset_closedBall.trans hCD) g.continuous.measurable g.norm_coe_le_norm c
  obtain ⟨Q,hQ⟩:=ellipticContinuousOn_compact_extend hK
    (show ContinuousOn (fun y:Spatial 2=>R^2-‖y‖^2) K from by fun_prop)
  let β:=α/(R^2+1)
  have hβ:0<β:=by unfold β;positivity
  let V(y:Spatial 2):ℝ:=U y-S y+3*α+β*Q y
  have hVc:ContinuousOn V D:=((hUc.sub hSc.continuousOn).add
    (continuousOn_const (c:=3*α))).add
    ((continuousOn_const (c:=β)).mul Q.continuous.continuousOn)
  have hVb:∀y,‖V y‖≤‖g‖+‖h‖+3*α+β*‖Q‖:=by
    intro y
    have h1:=norm_sub_le (U y) (S y)
    have h2:=norm_add_le (U y-S y) (3*α)
    have h3:=norm_add_le (U y-S y+3*α) (β*Q y)
    rw [norm_mul,Real.norm_of_nonneg hβ.le] at h3
    rw [Real.norm_of_nonneg (by positivity : 0≤3*α)] at h2
    unfold V
    nlinarith [hUb y,hSb y,Q.norm_coe_le_norm y,
      mul_le_mul_of_nonneg_left (Q.norm_coe_le_norm y) hβ.le]
  have hVS:planarStrictSupermean D V:=by
    intro c r hr hCD
    letI:IsProbabilityMeasure (harmonicMeasure (ball c r) c):=ellipticMeasure_probability_all (by norm_num) isOpen_ball isBounded_ball c
    have hIU:=ellipticRealExit_integrable (D:=ball c r) isOpen_ball c hUm hUb
    have hIS:=ellipticRealExit_integrable (D:=ball c r) isOpen_ball c hSc.measurable hSb
    have hIQ:=ellipticRealExit_integrable (D:=ball c r) isOpen_ball c Q.continuous.measurable Q.norm_coe_le_norm
    have hMeanQ:=planarConcaveDisk_mean Q hQ c hr (hCD.trans hDK)
    have hEQ:ellipticRealExit (ball c r) V c=
        U c-ellipticRealExit (ball c r) S c+3*α+β*(Q c-r^2):=by
      unfold ellipticRealExit V
      have hIUS:Integrable (fun y=>U y-S y) (harmonicMeasure (ball c r) c):=hIU.sub hIS
      have hIUSC:Integrable (fun y=>U y-S y+3*α) (harmonicMeasure (ball c r) c):=
        hIUS.add (integrable_const _)
      have hIQB:Integrable (fun y=>β*Q y) (harmonicMeasure (ball c r) c):=hIQ.const_mul _
      rw [integral_add hIUSC hIQB,
        integral_add hIUS (integrable_const _),integral_sub hIU hIS,
        integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul]
      change ellipticRealExit (ball c r) U c-ellipticRealExit (ball c r) S c+3*α+
        β*ellipticRealExit (ball c r) Q c=_
      rw [hUmean c r hr hCD,hMeanQ]
      rfl
    rw [hEQ]
    unfold V
    nlinarith [hSmean c r hr hCD,mul_pos hβ (sq_pos_of_pos hr)]
  have hVB:ellipticBoundaryLower D f (fun y=>(V y:EReal)):=by
    intro e he ε hε
    have heOut:e∈Dᶜ:=by rw [frontier,hD.interior_eq] at he;exact he.2
    have hNear:∀ᶠy in 𝓝[D] e,dist y e < interiorScale j/4:=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds e (by positivity [interiorScale_pos j]))
    have hFnear:∀ᶠy in 𝓝[D] e,f e-ε≤f y:=by
      exact (f.continuous.continuousAt (x:=e)).continuousWithinAt.eventually
        (Ici_mem_nhds (by linarith))
    filter_upwards [hNear,hFnear,self_mem_nhdsWithin] with y hy hFy hyD
    have hSY:‖S y-h y‖≤α:=by
      apply ellipticSmooth_local_error hs hHm hHb y (h y) α hα.le
      intro v hv
      have hyV:y-v∉A:=by
        intro hIn
        have hDist:dist (y-v) e≤dist (y-v) y+dist y e:=dist_triangle _ _ _
        have hV:dist (y-v) y=‖v‖:=by rw [dist_eq_norm,sub_sub_cancel_left,norm_neg]
        rw [hV] at hDist
        have hID:=infDist_le_dist_of_mem (x:=y-v) heOut
        change interiorScale j < infDist (y-v) Dᶜ at hIn
        linarith [hv.trans_le hs2,interiorScale_pos j]
      have hE:H (y-v)=h (y-v):=ellipticRealExit_outside hA h.continuous.measurable hyV
      rw [hE]
      have hDist:dist (y-v) y<δ:=by
        rw [dist_eq_norm,sub_sub_cancel_left,norm_neg]
        exact hv.trans_le (hs3.trans (by linarith))
      simpa [dist_eq_norm] using (hMod (y-v) (hShiftK y hyD v hv) y (hDK hyD) hDist).le
    have hQn:0≤Q y:=by
      rw [hQ y (hDK hyD)]
      have hN:‖y‖≤R:=by simpa [K,mem_closedBall,dist_zero_right] using hDK hyD
      nlinarith [norm_nonneg y]
    have hDCA:=hApprox y (hDK hyD)
    rw [Real.norm_eq_abs,abs_le] at hSY hDCA
    apply EReal.coe_le_coe_iff.mpr
    unfold V
    linarith [hUge y,mul_nonneg hβ.le hQn]
  have hFinal:V x≤ellipticRealExit D f x+η:=by
    have hFull:∀ᵐy∂harmonicMeasure D x,y∈frontier D:=
      ae_iff.mpr (ellipticMeasure_frontier_full hD hx)
    letI:=ellipticMeasure_probability_all (by norm_num) hD hB x
    have hI:=ellipticRealExit_integrable hD x g.continuous.measurable g.norm_coe_le_norm
    have hJ:=ellipticRealExit_integrable hD x h.continuous.measurable h.norm_coe_le_norm
    have hF:=ellipticRealExit_integrable hD x f.continuous.measurable f.norm_coe_le_norm
    have hE:U x-ellipticRealExit D h x≤ellipticRealExit D f x+α:=by
      have H0:=integral_mono_ae (hI.sub hJ) (hF.add (integrable_const α))
        (hFull.mono fun y hy=>by
          have HA:=hApprox y (hSub (frontier_subset_closure hy))
          rw [Real.norm_eq_abs,abs_le] at HA
          change g y-h y≤f y+α
          linarith)
      change (∫y,g y-h y∂harmonicMeasure D x)≤(∫y,f y+α∂harmonicMeasure D x) at H0
      rw [integral_sub hI hJ,integral_add hF (integrable_const _),integral_const,
        Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at H0
      exact H0
    have hQx:β*Q x≤α:=by
      rw [hQ x (hDK hx)]
      have H0:β*(R^2+1)=α:=by unfold β;field_simp
      nlinarith [mul_nonneg hβ.le (sq_nonneg ‖x‖)]
    have hA1:=hjH.le
    change ‖H x-ellipticRealExit D h x‖≤α at hA1
    rw [Real.norm_eq_abs,abs_le] at hA1 hSx
    unfold V α at *
    linarith
  exact ⟨V,hVc,hVS,⟨_,hVb⟩,hVB,hFinal⟩

#print axioms planarDisk_quadratic_mean
#print axioms planarConcaveDisk_mean
#print axioms planarUpper_candidate_approx
end Caloric.Actual
