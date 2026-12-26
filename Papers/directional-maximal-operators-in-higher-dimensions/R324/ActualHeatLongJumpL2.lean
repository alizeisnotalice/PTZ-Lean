import R324.ActualGaussianPathAveraging
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ}

/-- The real heat semigroup at arbitrary finite reversed times ending at
zero has uniform L² jump control. All Gaussian path law and averaging
premises are discharged in this theorem. -/
theorem actual_heatReal_long_jump_L2 (s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J:ℝ}(hM:∀x,|f x|≤M)
    (hlam:0<lam)(hJ:0<J)(hBudget:(∫⁻x,ENNReal.ofReal ((f x)^2))≤ENNReal.ofReal ((J/2)^2)):
    ENNReal.ofReal ((4*lam)^2)*(∫⁻x,(finiteJumpCount (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal (48*J^2):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→Time (n+1)→ℝ:=fun p i=>rootedHeatPath s f i.val p
  have ha:∀i,Measurable (fun p=>a p i):=fun i=>rootedHeatPath_measurable s hmf i.val
  have hi:∀x i,Integrable (fun z=>a (z,x) i) ν:=by
    intro x i
    apply (integrable_const M).mono' ((ha i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    have hh:=heatPath_bound s hmf hM i.val (x+(∑j:Fin (n+1),z j),z)
    simpa only [a,rootedHeatPath,Real.norm_eq_abs] using hh
  have hJump:∀u,0<u→(∫⁻p,(finiteJumpCount (a p) u:ℝ≥0∞) ∂ν.prod volume)≤ENNReal.ofReal ((J/u)^2):=by
    intro u hu
    let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun p=>(finiteJumpCount (fun i:Time (n+1)=>heatPath s f i.val p) u:ℝ≥0∞)
    have hmF:Measurable F:=jumpCount_ennreal_measurable _ (fun i=>heatPath_measurable s hmf i.val) _
    have hE:∀p:(Fin (n+1)→Plane)×Plane,(finiteJumpCount (a p) u:ℝ≥0∞)=F (p.2+(∑i:Fin (n+1),p.1 i),p.1):=fun _=>rfl
    simp_rw [hE]
    change (∫⁻p,F (p.2+(∑i:Fin (n+1),p.1 i),p.1) ∂(gaussianNoise n s).prod volume)≤_
    rw [actual_shifted_path_lintegral s F hmF]
    have hh:=actual_heatPath_jump_L2 (n:=n) s hs hmf hf hM (lam:=u/2) (by positivity)
    rw [show 2*(u/2)=u by ring,actual_terminal_path_energy s hEnd f hmf] at hh
    have hP:ENNReal.ofReal ((u/2)^2)*(∫⁻p,F p ∂gaussianPathMeasure n s)≤ENNReal.ofReal ((J/2)^2):=hh.trans hBudget
    have hEq:ENNReal.ofReal ((J/2)^2)=ENNReal.ofReal ((u/2)^2)*ENNReal.ofReal ((J/u)^2):=by
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp [hu.ne']
      <;> ring
    rw [hEq] at hP
    exact (ENNReal.mul_le_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) ENNReal.ofReal_ne_top).1 hP
  have hh:=actual_joint_jump_average_L2 volume ν a ha hi hlam hJ hJump
  have he:∀x i,(∫z,a (z,x) i ∂ν)=heatReal (s i.val+s i.val) f x:=fun x i=>
    actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x
  simp_rw [he] at hh
  exact hh
end
end R324
