import R366.ThetaUniquenessGrowth
namespace R366
open Set Filter Metric Complex
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 550000

/-- Actual elementary normal-family principle for an entire sequence with a
common Gaussian growth bound. Compactness is in the full product space and
Cauchy estimates upgrade the extracted ultrafilter limit to local uniform
convergence. -/
theorem entire_normal_family {A:ℝ}(hA:0≤A)(G:ℕ→ℂ→ℂ)
    (hG:∀j,Differentiable ℂ (G j))(hBound:∀j z,‖G j z‖≤Real.exp (A*‖z‖^2)):
    ∃ (F:ℂ→ℂ)(U:Ultrafilter ℕ), (U:Filter ℕ)≤atTop ∧
      TendstoLocallyUniformlyOn G F U univ ∧ Differentiable ℂ F ∧
      ∀z,‖F z‖≤Real.exp (A*‖z‖^2) := by
  let K:Set (ℂ→ℂ):=Set.pi univ (fun z=>closedBall 0 (Real.exp (A*‖z‖^2)))
  have hK:IsCompact K:=isCompact_univ_pi (fun z:ℂ=>isCompact_closedBall 0 (Real.exp (A*‖z‖^2)))
  have hGK:∀j,G j∈K:=fun j=>by
    intro z _
    simpa [mem_closedBall,dist_zero_right] using hBound j z
  obtain ⟨F,hFK,hCl⟩:=hK.exists_mapClusterPt (u:=G) (f:=atTop) (by
    rw [Filter.le_principal_iff]
    change ∀ᶠ j in atTop,G j∈K
    exact Eventually.of_forall hGK)
  obtain ⟨U,hU,hlim⟩:=mapClusterPt_iff_ultrafilter.mp hCl
  have hpoint:∀z,Tendsto (fun j=>G j z) U (𝓝 (F z)):=tendsto_pi_nhds.mp hlim
  have hLipschitz:∀x:ℂ,∃ M>0,∀j y, y∈ball x 1→‖G j y-G j x‖≤M*‖y-x‖:=by
    intro x
    let M:=Real.exp (A*(‖x‖+3)^2)
    have hM:0<M:=Real.exp_pos _
    refine ⟨M,hM,fun j y hy=>?_⟩
    apply Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ) (s:=ball x 1) (fun z _=>hG j z) ?_ (convex_ball x 1) (mem_ball_self zero_lt_one) hy
    intro z hz
    have hderiv:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=z) (R:=1) zero_lt_one (hG j).diffContOnCl (C:=M) (fun w hw=>?_ )
    simpa only [div_one] using hderiv
    have hw':‖w-z‖=1:=by simpa [mem_sphere,dist_eq_norm] using hw
    have hz':‖z-x‖<1:=by simpa [mem_ball,dist_eq_norm] using hz
    have hW:‖w‖≤‖x‖+3:=by
      calc ‖w‖=‖(w-z)+(z-x)+x‖:=by congr 1;ring
           _≤‖w-z‖+‖z-x‖+‖x‖:=(norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
           _≤_:=by linarith
    exact (hBound j w).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hW 2) hA))
  have hLoc:TendstoLocallyUniformlyOn G F U univ:=by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨M,hM,hL⟩:=hLipschitz x
    let r:=min 1 (ε/(4*M))
    have hr:0<r:=lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hM))
    refine ⟨ball x r,by simpa only [nhdsWithin_univ] using ball_mem_nhds x hr,?_⟩
    have hNear:∀ᶠ j in U,‖F x-G j x‖<ε/2:=by
      have H:=Metric.tendsto_nhds.mp (hpoint x) (ε/2) (by positivity)
      simpa [dist_eq_norm,norm_sub_rev] using H
    filter_upwards [hNear] with j hj y hy
    have hyr:‖y-x‖<r:=by simpa [mem_ball,dist_eq_norm] using hy
    have hy1:y∈ball x 1:=by rw[mem_ball,dist_eq_norm];exact hyr.trans_le (min_le_left _ _)
    have hD: M*‖y-x‖<ε/4:=by
      have H:=hyr.trans_le (min_le_right _ _)
      have H':‖y-x‖*(4*M)<ε:=(lt_div_iff₀ (by positivity : 0<4*M)).mp H
      linarith
    have hDF:‖F y-F x‖≤M*‖y-x‖:=by
      exact le_of_tendsto ((hpoint y).sub (hpoint x)).norm (Eventually.of_forall (fun j=>hL j y hy1))
    rw [dist_eq_norm]
    calc
      ‖F y-G j y‖=‖(F y-F x)+(F x-G j x)+(G j x-G j y)‖:=by congr 1;ring
      _≤‖F y-F x‖+‖F x-G j x‖+‖G j x-G j y‖:=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _<ε:=by rw[norm_sub_rev (G j x) (G j y)];linarith[hDF,hL j y hy1]
  refine ⟨F,U,hU,hLoc,?_ ,?_⟩
  · exact differentiableOn_univ.mp (hLoc.differentiableOn (Eventually.of_forall (fun j=>(hG j).differentiableOn)) isOpen_univ)
  · intro z
    have H:=hFK z (mem_univ z)
    simpa [mem_closedBall,dist_zero_right] using H

end
end R366
