import R324.ActualAdaptiveAllLp
import R324.ActualFixedBregmanLp
import R324.ActualFixedAboveLp
import R324.ActualJointJumpAverageLp
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000

lemma fixedCompleted_jump_bound (a:ℕ→ℝ){c:ℝ}(hc:0≤c)(N:ℕ):
    c^2*(finiteJumpCount (fun i:Time N=>a i.val) (2*c):ℝ)≤fixedCompletedEnergy a c N:=by
  let b:Time N→ℝ:=fun i=>a i.val
  have hC:finiteJumpCount b (2*c)≤(acceptedTimes b c).card:=finiteJumpCount_le_greedyStops b hc
  have hE:=greedyStops_energy_bound b hc
  have hC':(finiteJumpCount b (2*c):ℝ)≤((acceptedTimes b c).card:ℝ):=by exact_mod_cast hC
  refine (mul_le_mul_of_nonneg_left hC' (sq_nonneg c)).trans ?_
  rw [fixedCompleted_eq,completedEnergy_finite_eq a c (N:=N) (k:=N) le_rfl]
  exact hE

theorem actual_heatPath_fixed_completed_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c p:ℝ}(hM:∀x,|g x|≤M)(hc:0≤c)(hp:1<p):
    (∫⁻z,ENNReal.ofReal ((fixedCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^(p/2)) ∂gaussianPathMeasure n s)≤
      heatAdaptiveLpC p*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  unfold heatAdaptiveLpC
  split_ifs with h
  · exact actual_heatPath_fixed_completed_Lp_below_two s hs hmg hg hM hp h
  · have ht:=actual_heatPath_fixed_completed_Lp_above_two (n:=n) s hs hmg hg hM hc (r:=p/2) (by linarith)
    rw [show 2*(p/2)=p by ring] at ht
    exact ht

theorem actual_heatPath_jump_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c p:ℝ}(hM:∀x,|g x|≤M)(hc:0<c)(hp:1<p):
    ENNReal.ofReal (c^p)*(∫⁻z,(finiteJumpCount (fun i:Time (n+1)=>heatPath s g i.val z) (2*c):ℝ≥0∞)^(p/2) ∂gaussianPathMeasure n s)≤
      heatAdaptiveLpC p*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  let N:=fun z:Plane×(Fin (n+1)→Plane)=>finiteJumpCount (fun i:Time (n+1)=>heatPath s g i.val z) (2*c)
  have hN:Measurable (fun z=>(N z:ℝ≥0∞)):=jumpCount_ennreal_measurable _ (fun i=>heatPath_measurable s hmg i.val) _
  have hPt:∀z,ENNReal.ofReal (c^p)*(N z:ℝ≥0∞)^(p/2)≤ENNReal.ofReal ((fixedCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^(p/2)):=by
    intro z
    have h:=Real.rpow_le_rpow (mul_nonneg (sq_nonneg c) (Nat.cast_nonneg _)) (fixedCompleted_jump_bound (fun i=>heatPath s g i z) hc.le (n+1)) (show 0≤p/2 by positivity)
    rw [Real.mul_rpow (sq_nonneg c) (Nat.cast_nonneg _),←Real.rpow_natCast,←Real.rpow_mul hc.le] at h
    norm_num at h
    rw [show 2*(p/2)=p by ring] at h
    have hE:=ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (show 0≤p/2 by positivity)] at hE
    norm_cast at hE
    try exact hE
  rw [←lintegral_const_mul _ (hN.pow_const (p/2))]
  exact (lintegral_mono hPt).trans (actual_heatPath_fixed_completed_Lp s hs hmg hg hM hc.le hp)

def heatJumpR (p:ℝ):ℝ:=max 1 (2/p)
lemma heatJumpR_one_le (p:ℝ):1≤heatJumpR p:=le_max_left _ _
lemma heatJumpR_lt_two {p:ℝ}(hp:1<p):heatJumpR p<2:=max_lt (by norm_num) ((div_lt_iff₀ (by linarith)).2 (by linarith))
lemma heatJumpR_mul_half {p:ℝ}(hp:1<p):1≤heatJumpR p*(p/2):=by
  exact (show (2/p)*(p/2)=1 by field_simp).ge.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- True heat path joint jump at all p>1, including probability averaging
where no fiberwise bound is asserted. -/
theorem actual_heatReal_long_jump_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J p:ℝ}(hM:∀x,|f x|≤M)
    (hlam:0<lam)(hJ:0<J)(hp:1<p)
    (hBudget:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p))≤ENNReal.ofReal ((J/2)^p)):
    positiveMoment volume (p/2) (fun x=>(finiteJumpCount (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((J/lam)^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→Time (n+1)→ℝ:=fun z i=>rootedHeatPath s f i.val z
  have ha:∀i,Measurable (fun z=>a z i):=fun i=>rootedHeatPath_measurable s hmf i.val
  have hi:∀x i,Integrable (fun z=>a (z,x) i) ν:=by
    intro x i
    apply (integrable_const M).mono' ((ha i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    have hh:=heatPath_bound s hmf hM i.val (x+(∑j:Fin (n+1),z j),z)
    simpa only [a,rootedHeatPath,Real.norm_eq_abs] using hh
  have hp0:0<p:=by linarith
  have hJump:∀u,0<u→positiveMoment (ν.prod volume) (p/2) (fun z=>(finiteJumpCount (a z) u:ℝ≥0∞))≤
      ENNReal.ofReal ((J/u)^(2*min 1 (p/2))):=by
    intro u hu
    rw [positiveMoment_le_iff _ (by positivity)]
    let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z=>(finiteJumpCount (fun i:Time (n+1)=>heatPath s f i.val z) u:ℝ≥0∞)^(p/2)
    have hmF:Measurable F:=(jumpCount_ennreal_measurable _ (fun i=>heatPath_measurable s hmf i.val) _).pow_const _
    change (∫⁻z,F (z.2+(∑i:Fin (n+1),z.1 i),z.1) ∂ν.prod volume)≤_
    rw [actual_shifted_path_lintegral s F hmF]
    have hh:=actual_heatPath_jump_Lp (n:=n) s hs hmf hf hM (c:=u/2) (by positivity) hp
    rw [show 2*(u/2)=u by ring,actual_terminal_path_energy_Lp s hEnd f hmf p] at hh
    have hP:ENNReal.ofReal ((u/2)^p)*(∫⁻z,F z ∂gaussianPathMeasure n s)≤ENNReal.ofReal ((J/2)^p):=hh.trans hBudget
    have hEq:ENNReal.ofReal ((J/2)^p)=ENNReal.ofReal ((u/2)^p)*ENNReal.ofReal ((J/u)^p):=by
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),←Real.mul_rpow (by positivity) (by positivity)]
      congr 2
      field_simp <;> ring
    rw [hEq] at hP
    have hRaw:∫⁻z,F z ∂gaussianPathMeasure n s≤ENNReal.ofReal ((J/u)^p):=
      (ENNReal.mul_le_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _))) ENNReal.ofReal_ne_top).1 hP
    refine hRaw.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity),←Real.rpow_mul (by positivity)]
    congr 2
    rcases le_total (p/2) 1 with h|h
    · rw [min_eq_right h,max_eq_left h];ring
    · rw [min_eq_left h,max_eq_right h];ring
  have hh:=actual_joint_normalized_jump_average volume ν a ha hi (r:=heatJumpR p) (s:=p/2)
    (heatJumpR_one_le _) (heatJumpR_lt_two hp) (by positivity) (heatJumpR_mul_half hp) hlam hJ hJump
  have he:∀x i,(∫z,a (z,x) i ∂ν)=heatReal (s i.val+s i.val) f x:=fun x i=>
    actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x
  simp_rw [he] at hh
  exact hh
end
end R324
