import R157.HardyPhysicalFrameCriterion
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
namespace R157
open Set Filter Metric
open scoped Topology ENNReal lp InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {m n s:ℕ}
lemma two_ranges_joint_unit_annihilator (B:VChannel n→L[ℂ]VChannel m)
    (Q:VChannel s→L[ℂ]VChannel m)
    (h:Module.finrank ℂ B.range+s<m):
    ∃v:VChannel m,‖v‖=1 ∧ B.adjoint v=0 ∧ Q.adjoint v=0:=by
  let W:=B.range⊔Q.range
  have hQ:Module.finrank ℂ Q.range ≤ s:=by
    have H:=Q.toLinearMap.finrank_range_le
    simpa [finrank_euclideanSpace_fin] using H
  have hW:Module.finrank ℂ W<m:=by
    have H:=Submodule.finrank_sup_add_finrank_inf_eq B.range Q.range
    unfold W
    omega
  have hOrth:Module.finrank ℂ Wᗮ>0:=by
    have H:=Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin] at H
    omega
  have hNon:Wᗮ ≠ ⊥:=by
    intro H
    rw [H,finrank_bot] at hOrth
    omega
  obtain ⟨w,hw,hw0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hNon
  have hBw:w∈B.rangeᗮ:=Submodule.orthogonal_le le_sup_left hw
  have hQw:w∈Q.rangeᗮ:=Submodule.orthogonal_le le_sup_right hw
  rw [ContinuousLinearMap.orthogonal_range] at hBw hQw
  have hB':B.adjoint w=0:=hBw
  have hQ':Q.adjoint w=0:=hQw
  let v:=((‖w‖⁻¹:ℝ):ℂ)•w
  refine ⟨v,?_ ,?_ ,?_⟩
  · unfold v
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hw0
  · simp [v,map_smul,hB']
  · simp [v,map_smul,hQ']

lemma interior_near_closed_disk {z0:ℂ}(hz0:‖z0‖≤1):
    ∀ε>0,∃z:ℂ,‖z‖<1∧‖z-z0‖<ε:=by
  intro ε hε
  let r:=min (1/2:ℝ) (ε/2)
  have hr:0<r:=lt_min (by norm_num) (by positivity)
  have hr1:r ≤ 1/2:=min_le_left _ _
  refine ⟨((1-r:ℝ):ℂ)*z0,?_ ,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_right (by linarith) hz0).trans_lt (by linarith)
  · have he:((1-r:ℝ):ℂ)*z0-z0=-(r:ℂ)*z0:=by push_cast;ring
    rw [he,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le hz0).trans_lt ((min_le_right _ _).trans_lt (by linarith))

/-- For any fixed closed-disk point of the original matrix symbol, a
smaller appended-column count cannot satisfy a uniform row lower bound.
The potentially only-disk-analytic new columns are never evaluated at
the boundary point. This is the exact lower necessity of Prop. 6.3. -/
theorem actual_Hardy_completion_closed_boundary_necessary
    (P:ℂ→VChannel n→L[ℂ]VChannel m)(Q:ℂ→VChannel s→L[ℂ]VChannel m)
    {z0:ℂ}(hz0:‖z0‖ ≤ 1)(hCont:ContinuousAt P z0){c:ℝ}(hc:0<c)
    (hRow:∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,
      c^2*‖v‖^2 ≤ ‖(P z).adjoint v‖^2+‖(Q z).adjoint v‖^2):
    m-Module.finrank ℂ (P z0).range ≤ s:=by
  by_contra! H
  have hRank:Module.finrank ℂ (P z0).range+s<m:=by omega
  have hz:=interior_near_closed_disk hz0
  obtain ⟨δ,hδ,hP⟩:=(Metric.continuousAt_iff.mp hCont) c hc
  obtain ⟨z,hzi,hzDist⟩:=hz δ hδ
  obtain ⟨v,hv,hPv,hQv⟩:=two_ranges_joint_unit_annihilator (P z0) (Q z) hRank
  have hdz:dist z z0 < δ:=by simpa only [dist_eq_norm] using hzDist
  have hPd:dist (P z) (P z0)<c:=hP hdz
  have hNorm:‖P z-P z0‖<c:=by simpa only [dist_eq_norm] using hPd
  have hDiff:(P z).adjoint v=(P z-P z0).adjoint v:=by
    have hSub:(P z-P z0).adjoint=(P z).adjoint-(P z0).adjoint:=
      map_sub ContinuousLinearMap.adjoint (P z) (P z0)
    rw [hSub,ContinuousLinearMap.sub_apply,hPv,sub_zero]
  have hSmall:‖(P z).adjoint v‖<c:=by
    rw [hDiff]
    refine ((ContinuousLinearMap.adjoint (P z-P z0)).le_opNorm v).trans_lt ?_
    rw [ContinuousLinearMap.adjoint.norm_map,hv,mul_one]
    exact hNorm
  have hR:=hRow z hzi v
  rw [hv,hQv,norm_zero,zero_pow (by norm_num:2 ≠ 0),add_zero,one_pow,mul_one] at hR
  have hSq:‖(P z).adjoint v‖^2<c^2:=(sq_lt_sq₀ (norm_nonneg _) hc.le).2 hSmall
  exact (not_lt_of_ge hR) hSq
end
end R157
