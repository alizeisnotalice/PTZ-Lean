import R356.ActualPVRadial
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2700000

def pvSub {d:ℕ} (f:Space d→ℂ) (x z:Space d):ℂ:=
  f (x-z)-(closedBall (0:Space d) 1).indicator (fun _=>f x) z

lemma pvSub_measurable {d:ℕ} {f:Space d→ℂ} (hf:Continuous f) (x:Space d):
    Measurable (pvSub f x):=
  (hf.measurable.comp (measurable_const.sub measurable_id)).sub
    (measurable_const.indicator measurableSet_closedBall)

lemma local_difference_bound {d:ℕ} {f:Space d→ℂ} (hf:ContDiff ℝ 1 f) (x:Space d):
    ∃ D>0,∀ z:Space d,‖z‖≤1→‖f (x-z)-f x‖≤D*‖z‖:=by
  have hDiff:Continuous (fderiv ℝ f):=hf.continuous_fderiv (by norm_num)
  obtain ⟨D,hD⟩:=(isCompact_closedBall x 1).exists_bound_of_continuousOn hDiff.continuousOn
  refine ⟨max D 1,by positivity,?_⟩
  intro z hz
  have hX:x∈closedBall x (1:ℝ):=mem_closedBall_self zero_le_one
  have hY:x-z∈closedBall x (1:ℝ):=by simpa [mem_closedBall,dist_eq_norm] using hz
  have H:=Convex.norm_image_sub_le_of_norm_fderiv_le (C:=max D 1)
    (fun y _=>hf.differentiable le_rfl y) (fun y hy=>(hD y hy).trans (le_max_left _ _))
    (convex_closedBall x 1) hX hY
  simpa using H

lemma pvSub_dominating {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {f:Space d→ℂ} (hf:ContDiff ℝ 1 f) (hI:Integrable f) (x:Space d):
    ∃ B:Space d→ℝ,Integrable B ∧ ∀ z,‖kernelScalar k P z*pvSub f x z‖≤B z:=by
  obtain ⟨C,hC,hK⟩:=kernelScalar_bound hd hk hP
  obtain ⟨D,hD,hL⟩:=local_difference_bound hf x
  let N:=fun z:Space d=>(Ioc (0:ℝ) 1).indicator (fun r=>r^(-((d-1:ℕ):ℝ))) ‖z‖
  let B:=fun z:Space d=>C*D*N z+C*‖f (x-z)‖
  have hI':Integrable B:=((radial_near_integrable hd).const_mul (C*D)).add ((hI.norm.comp_sub_left x).const_mul C)
  refine ⟨B,hI',?_⟩
  intro z
  have hN:0≤N z:=indicator_nonneg (fun r h=>Real.rpow_nonneg (le_of_lt h.1) _) _
  have hBn:0≤B z:=by unfold B;positivity
  by_cases hz:z=0
  · subst z
    simp [kernelScalar,zero_pow (by omega:d+k≠0),hBn]
  have hR:0<‖z‖:=norm_pos_iff.mpr hz
  rw [norm_mul]
  by_cases hZ:‖z‖≤1
  · have hMem:z∈closedBall (0:Space d) 1:=by simpa [mem_closedBall,dist_zero_right] using hZ
    have hNmem:‖z‖∈Ioc (0:ℝ) 1:=⟨hR,hZ⟩
    unfold pvSub B N
    rw [indicator_of_mem hMem,indicator_of_mem hNmem]
    calc
      _≤(C/‖z‖^d)*(D*‖z‖):=mul_le_mul (hK z) (hL z hZ) (norm_nonneg _) (by positivity)
      _=C*D*‖z‖^(-((d-1:ℕ):ℝ)):=by
        rw [Real.rpow_neg hR.le,Real.rpow_natCast]
        have hE:‖z‖^d=‖z‖^(d-1)*‖z‖:=(congrArg (fun j:ℕ=>‖z‖^j) (show d=d-1+1 by omega)).trans (pow_succ _ _)
        rw [hE];field_simp [hR.ne'];ring
      _≤_:=le_add_of_nonneg_right (by positivity)
  · have hM:z∉closedBall (0:Space d) 1:=by simpa [mem_closedBall,dist_zero_right] using hZ
    unfold pvSub
    rw [indicator_of_notMem hM,sub_zero]
    have hPow:1≤‖z‖^d:=one_le_pow₀ (le_of_not_ge hZ)
    have hKC:‖kernelScalar k P z‖≤C:=(hK z).trans (div_le_self hC.le hPow)
    calc
      _≤C*‖f (x-z)‖:=mul_le_mul_of_nonneg_right hKC (norm_nonneg _)
      _≤B z:=le_add_of_nonneg_left (mul_nonneg (mul_nonneg hC.le hD.le) hN)

lemma pvSub_integrable {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {f:Space d→ℂ} (hf:ContDiff ℝ 1 f) (hI:Integrable f) (x:Space d):
    Integrable (fun z=>kernelScalar k P z*pvSub f x z):=by
  obtain ⟨B,hB,hBd⟩:=pvSub_dominating hd hk hP hf hI x
  exact hB.mono' ((kernelScalar_measurable k hP.smooth.continuous).mul (pvSub_measurable hf.continuous x)).aestronglyMeasurable
    (Eventually.of_forall hBd)

end
end R356.Actual
