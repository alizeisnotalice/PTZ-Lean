import R17.DirectionAbsorption

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z]

lemma expectedReplacement_le_one {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ)
    (hφ:∀z,0≤φ z) (hs:∑z,φ z=1) (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1):
    expectedReplacement τ lab θ φ u≤1 := by
  unfold expectedReplacement
  calc
    _≤∑n,u n*1:=sum_le_sum fun n _=>mul_le_mul_of_nonneg_left (replacementRate_le_one hτ lab θ φ hφ hs n) (hu n)
    _=1:=by simpa using hum

/-- Piecewise changing absorbing sets. A bad step (mark or angular
defect) is charged at most two, accounting both for a possible replacement
and for changing the reference absorbing set. Good stretches cost at
most one total by telescoping actual probability masses. -/
theorem replacement_path_budget {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ)
    (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1)
    (S:ℕ→Finset I) (bad:ℕ→Bool) (N:ℕ)
    (hS:∀k<N,bad k=false→ S (k+1)=S k)
    (hν:∀k<N,bad k=false→∀z,φ k z≠0→ ν k z∈S k)
    (hzero:∀k<N,bad k=false→∀n∈S k,∀z,φ k z≠0→ replaceProbability τ (lab n) (θ k z)=0):
    let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
    (∑k∈range N,expectedReplacement τ lab (θ k) (φ k) (marginals P u k))≤
      1+2*∑k∈range N,(if bad k then 1 else (0:ℝ)) := by
  let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
  have hP:∀k,RowStochastic (P k):=fun k=>replacementRow_stochastic hτ lab (θ k) (ν k) (φ k) (hφ k) (hs k)
  have hmn:=marginals_nonneg P u hu hP
  have hm:∀k,∑i,marginals P u k i=1:=by
    intro k
    induction k with
    | zero => exact hum
    | succ k ih =>
      change (∑i,rowPush (marginals P u k) (P k) i)=1
      rw [rowPush_mass _ (hP k),ih]
  let M:=fun k=>subsetMass (S k) (marginals P u k)
  let R:=fun k=>expectedReplacement τ lab (θ k) (φ k) (marginals P u k)
  have hM0:∀k,0≤M k:=fun k=>subsetMass_nonneg _ _ (hmn k)
  have hM1:∀k,M k≤1:=fun k=>(subsetMass_le_total _ _ (hmn k)).trans_eq (hm k)
  have hR1:∀k,R k≤1:=fun k=>expectedReplacement_le_one hτ lab (θ k) (φ k) (hφ k) (hs k)
    (marginals P u k) (hmn k) (hm k)
  have hstep:∀k<N,R k≤M (k+1)-M k+2*(if bad k then 1 else (0:ℝ)) := by
    intro k hk
    cases he:bad k
    · have H:=good_step_absorption lab (θ k) (ν k) (φ k) (hs k) (S k)
        (hν k hk he) (hzero k hk he) (marginals P u k)
      change subsetMass (S k) (marginals P u (k+1))=M k+R k at H
      have H':M (k+1)=M k+R k:=by
        unfold M
        rw [hS k hk he]
        exact H
      simp [he]
      linarith
    · simp [he]
      linarith [hR1 k,hM0 (k+1),hM1 k]
  have htel:∀k≤N,(∑j∈range k,R j)+M 0≤M k+2*∑j∈range k,(if bad j then 1 else (0:ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [sum_range_succ,sum_range_succ]
      linarith [ih (by omega),hstep k (by omega)]
  change (∑k∈range N,R k)≤_
  linarith [htel N le_rfl,hM0 0,hM1 N]

/-- Concrete angular net specialization: all preferred target centers
during each good step lie within 3τ/16 of the current marked direction;
the good step cannot change that direction. This is the deterministic
path estimate used before integrating birth masses. -/
theorem angular_path_budget {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ)
    (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1)
    (mark:ℕ→X d) (bad:ℕ→Bool) (N:ℕ)
    (hmark:∀k<N,bad k=false→ mark (k+1)=mark k)
    (hnear:∀k<N,bad k=false→∀z,φ k z≠0→‖θ k z-mark k‖≤3*τ/16)
    (hν:∀k z,‖lab (ν k z)-θ k z‖≤τ/16):
    let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
    (∑k∈range N,expectedReplacement τ lab (θ k) (φ k) (marginals P u k))≤
      1+2*∑k∈range N,(if bad k then 1 else (0:ℝ)) := by
  let S:=fun k=>univ.filter (fun n=>‖lab n-mark k‖≤τ/4)
  refine replacement_path_budget hτ lab θ ν φ hφ hs u hu hum S bad N ?_ ?_ ?_
  · intro k hk hb
    unfold S
    rw [hmark k hk hb]
  · intro k hk hb
    exact (good_geometry_absorption hτ lab (θ k) (ν k) (φ k) (mark k) (hnear k hk hb) (hν k)).1
  · intro k hk hb
    exact (good_geometry_absorption hτ lab (θ k) (ν k) (φ k) (mark k) (hnear k hk hb) (hν k)).2

end
end R17
