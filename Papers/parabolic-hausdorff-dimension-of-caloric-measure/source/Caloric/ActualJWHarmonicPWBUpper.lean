import Caloric.ActualPlanarPerronResolution
/-! A nonnegative classical harmonic function dominating bounded
continuous data inside a bounded open domain is a genuine upper
bound for the actual Brownian exit expectation. The possible
unbounded boundary behavior is allowed: a positive concave
quadratic perturbation produces the strict Perron upper member,
then is removed. Source-only candidate. -/
noncomputable section
open scoped ENNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory InnerProductSpace

/-- The explicit bounded concave quadratic on a closed spatial
ball, extended by zero; no abstract extension choice required. -/
def jwConcaveBCF (L:ℝ):Spatial 2→ᵇℝ:=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x=>max 0 (L^2-‖x‖^2), continuous_const.max
      (continuous_const.sub (continuous_norm.pow 2))⟩ (L^2) (by
      intro x y
      change dist (max 0 (L^2-‖x‖^2)) (max 0 (L^2-‖y‖^2))≤L^2
      rw [Real.dist_eq,abs_le]
      have hx:0≤max 0 (L^2-‖x‖^2)∧max 0 (L^2-‖x‖^2)≤L^2:=
        ⟨le_max_left _ _,max_le (sq_nonneg _) (by nlinarith)⟩
      have hy:0≤max 0 (L^2-‖y‖^2)∧max 0 (L^2-‖y‖^2)≤L^2:=
        ⟨le_max_left _ _,max_le (sq_nonneg _) (by nlinarith)⟩
      exact ⟨by linarith,by linarith⟩)

theorem jwConcaveBCF_on_ball {L:ℝ}(hL:0≤L){x:Spatial 2}
    (hx:x∈closedBall (0:Spatial 2) L):jwConcaveBCF L x=L^2-‖x‖^2:=by
  change max 0 (L^2-‖x‖^2)=_
  apply max_eq_right
  have hh:‖x‖≤L:=by simpa [mem_closedBall,dist_zero_right] using hx
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hL (norm_nonneg x))]

theorem jwConcaveBCF_nonneg (L:ℝ)(x:Spatial 2):0≤jwConcaveBCF L x:=
  le_max_left _ _

theorem jw_harmonic_PWB_upper
    {D:Set (Spatial 2)}(hD:IsOpen D){L:ℝ}(hL:0≤L)
    (hBound:D⊆closedBall (0:Spatial 2) L)
    (g:ℂ→ℝ)
    (hH:∀z∈diskCoordinate '' D,HarmonicAt g z)
    (hg:∀x∈D,0≤g (diskCoordinate x))
    (f:Spatial 2→ᵇℝ)(hf:∀x∈D,f x≤g (diskCoordinate x))
    {x:Spatial 2}(hx:x∈D):
    ellipticRealExit D f x≤g (diskCoordinate x):=by
  let G:Spatial 2→ℝ:=g∘diskCoordinate
  let Q:=jwConcaveBCF L
  have hG:ContinuousOn G D:=by
    have hCont:ContinuousOn g (diskCoordinate '' D):=
      (show HarmonicOnNhd g (diskCoordinate '' D) from hH).continuousOn
    exact hCont.comp diskCoordinate.continuous.continuousOn
      (fun x hx=>mem_image_of_mem _ hx)
  have hMajor(ε:ℝ)(hε:0<ε):
      ellipticRealExit D f x≤G x+ε*Q x:=by
    let W:Spatial 2→ℝ:=fun y=>G y+ε*Q y
    have hW:ContinuousOn W D:=hG.add
      (continuous_const.mul Q.continuous).continuousOn
    have hStrict:planarStrictSupermean D W:=by
      intro c r hr hSub
      let μ:=harmonicMeasure (ball c r) c
      haveI:IsProbabilityMeasure μ:=ellipticMeasure_probability_all (by norm_num)
        isOpen_ball isBounded_ball c
      have hFull:∀ᵐy∂μ,y∈sphere c r:=by
        have H:=ellipticMeasure_frontier_full isOpen_ball (show c∈ball c r by simp [hr])
        rw [frontier_ball _ hr.ne'] at H
        exact ae_iff.mpr H
      obtain ⟨G',hG'⟩:=ellipticContinuousOn_compact_extend (isCompact_sphere c r)
        (hG.mono (sphere_subset_closedBall.trans hSub))
      have hiG':Integrable G' μ:=ellipticRealExit_integrable (D:=ball c r)
        isOpen_ball c G'.continuous.measurable G'.norm_coe_le_norm
      have hiG:Integrable G μ:=hiG'.congr (hFull.mono fun y hy=>hG' y hy)
      have hiQ:Integrable Q μ:=ellipticRealExit_integrable (D:=ball c r)
        isOpen_ball c Q.continuous.measurable Q.norm_coe_le_norm
      have hLocal:HarmonicOnNhd g (closedBall (diskCoordinate c) r):=by
        intro z hz
        apply hH z
        refine ⟨diskCoordinate.symm z,?_ ,diskCoordinate.apply_symm_apply _⟩
        exact hSub (planarCoordinate_closedBall.mp (by simpa using hz))
      have hGmean:ellipticRealExit (ball c r) G c=G c:=
        planarClassical_local_mean c hr hLocal
      have hQmean:=planarConcaveDisk_mean Q
        (fun y hy=>jwConcaveBCF_on_ball hL hy) c hr (hSub.trans hBound)
      have hMean:ellipticRealExit (ball c r) W c=G c+ε*(Q c-r^2):=by
        unfold ellipticRealExit W
        rw [integral_add hiG (hiQ.const_mul ε),integral_const_mul]
        change ellipticRealExit (ball c r) G c+
          ε*ellipticRealExit (ball c r) Q c=_
        rw [hGmean,hQmean]
      rw [hMean]
      unfold W
      nlinarith [mul_pos hε (sq_pos_of_pos hr)]
    have hWB:ellipticBoundaryLower D f (fun y=>(W y:EReal)):=by
      intro e he δ hδ
      have hFnear:∀ᶠ y in 𝓝[D] e,f e-δ≤f y:=
        (f.continuous.continuousAt (x:=e)).continuousWithinAt.eventually
          (Ici_mem_nhds (by linarith))
      filter_upwards [hFnear,self_mem_nhdsWithin] with y hy hyD
      apply EReal.coe_le_coe_iff.mpr
      have hWle:g (diskCoordinate y)≤W y:=by
        unfold W G
        exact le_add_of_nonneg_right (mul_nonneg hε.le (jwConcaveBCF_nonneg L y))
      exact hy.trans ((hf y hyD).trans hWle)
    have hLower:∃C:ℝ,∀y∈D,C≤W y:=by
      refine ⟨0,fun y hy=>?_⟩
      exact add_nonneg (hg y hy) (mul_nonneg hε.le (jwConcaveBCF_nonneg L y))
    have hMember:=planarUpper_strict_candidate hW hStrict hLower hWB
    have hP:=planarPerronUpper_le_member hMember x
    rw [actual_planar_upper_resolutive hD (isBounded_closedBall.subset hBound) f hx] at hP
    exact EReal.coe_le_coe_iff.mp hP
  change ellipticRealExit D f x≤G x
  by_contra H
  have hgap:0<ellipticRealExit D f x-G x:=sub_pos.mpr (lt_of_not_ge H)
  let ε:ℝ:=(ellipticRealExit D f x-G x)/(2*(Q x+1))
  have hQ0:0≤Q x:=jwConcaveBCF_nonneg L x
  have hden:0<2*(Q x+1):=by positivity
  have hε:0<ε:=div_pos hgap hden
  have hMaj:=hMajor ε hε
  have hEq:ε*(2*(Q x+1))=ellipticRealExit D f x-G x:=by
    unfold ε
    exact div_mul_cancel₀ _ hden.ne'
  nlinarith [mul_nonneg hε.le hQ0]

#print axioms jwConcaveBCF_on_ball
#print axioms jw_harmonic_PWB_upper
end Caloric.Actual
