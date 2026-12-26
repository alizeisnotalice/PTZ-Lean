import R324.ActualFixedCore
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

lemma fixedCompleted_zero (a:ℕ→ℝ)(c:ℝ):fixedCompletedEnergy a c 0=0:=by simp [fixedCompletedEnergy,fixedResetSquare]
lemma fixedCompleted_step (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    fixedCompletedEnergy a c (k+1)=fixedCompletedEnergy a c k+fixedResetSquare a c (k+1):=by
  unfold fixedCompletedEnergy
  rw [Finset.sum_range_succ]
lemma fixedCompleted_mono (a:ℕ→ℝ)(c:ℝ):Monotone (fixedCompletedEnergy a c):=
  monotone_nat_of_le_succ (fun k=>by rw [fixedCompleted_step];exact le_add_of_nonneg_right (fixedResetSquare_nonneg _ _ _))
lemma fixedResetSquare_le_absMax (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    fixedResetSquare a c k≤4*(runningAbsMax a k)^2:=by
  unfold fixedResetSquare
  split_ifs with hj hr
  · positivity
  · have hB:|a k-fixedHeld a c (k-1)|≤2*runningAbsMax a k:=
      (abs_sub _ _).trans (by linarith [runningAbsMax_ge a (show k≤k from le_rfl),
        (fixedHeld_bound a c (k-1)).trans (runningAbsMax_mono a (Nat.sub_le _ _))])
    have h:=pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [sq_abs] at h
    nlinarith only [h]
  · positivity
lemma fixedWeight_increment_pending_zero (a:ℕ→ℝ)(c r:ℝ)(k:ℕ):
    ((fixedCompletedEnergy a c (k+1))^(r-1)-(fixedCompletedEnergy a c k)^(r-1))*
      (fixedPending a c (k+1))^2=0:=by
  by_cases h:c < |a (k+1)-fixedHeld a c k|
  · rw [fixedPending,fixedHeld,if_pos h,sub_self,zero_pow (by norm_num:2≠0),mul_zero]
  · rw [fixedCompleted_step]
    have he:fixedResetSquare a c (k+1)=0:=by unfold fixedResetSquare;rw [if_neg (by omega),Nat.add_sub_cancel,if_neg h]
    rw [he,add_zero,sub_self,zero_mul]

/-- Literal predictable weighted completed-energy payment; exact
compensation term vanishes whenever a new adaptive reset occurs. -/
lemma fixed_weighted_completed_le_total (a:ℕ→ℝ)(c r:ℝ)(N:ℕ):
    (∑k∈Finset.range N,(fixedCompletedEnergy a c k)^(r-1)*fixedResetSquare a c (k+1))≤
    ∑k∈Finset.range N,(fixedCompletedEnergy a c k)^(r-1)*
      (fixedTotalEnergy a c (k+1)-fixedTotalEnergy a c k):=by
  let w:=fun k=>(fixedCompletedEnergy a c k)^(r-1)
  let H:=fun k=>w k*(fixedPending a c k)^2
  have hIdentity:∀k,w k*(fixedTotalEnergy a c (k+1)-fixedTotalEnergy a c k)=
      w k*fixedResetSquare a c (k+1)+(H (k+1)-H k):=by
    intro k
    unfold fixedTotalEnergy H
    rw [fixedCompleted_step]
    have h:=fixedWeight_increment_pending_zero a c r k
    change (w (k+1)-w k)*(fixedPending a c (k+1))^2=0 at h
    rw [sub_mul] at h
    ring_nf at h ⊢
    linarith only [h]
  change (∑k∈Finset.range N,w k*fixedResetSquare a c (k+1))≤∑k∈Finset.range N,w k*(fixedTotalEnergy a c (k+1)-fixedTotalEnergy a c k)
  simp_rw [hIdentity,Finset.sum_add_distrib]
  have hTel:∑k∈Finset.range N,(H (k+1)-H k)=H N-H 0:=Finset.sum_range_sub H N
  have h0:H 0=0:=by unfold H; simp [fixedPending,fixedHeld]
  rw [hTel,h0,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (fixedCompleted_nonneg _ _ _) _) (sq_nonneg _))

lemma fixed_completed_power_budget (a:ℕ→ℝ)(c:ℝ){r:ℝ}(hr:1<r)(N:ℕ):
    (fixedCompletedEnergy a c N)^r≤r*(2:ℝ)^(r-1)*
      ((∑k∈Finset.range N,(fixedCompletedEnergy a c k)^(r-1)*fixedResetSquare a c (k+1))+
      (4*(runningAbsMax a N)^2)^(r-1)*fixedCompletedEnergy a c N):=by
  let C:=fixedCompletedEnergy a c
  let d:=fun k=>fixedResetSquare a c (k+1)
  let G:=4*(runningAbsMax a N)^2
  let H:=r*(2:ℝ)^(r-1)
  have hH:0≤H:=by unfold H;positivity
  have hC:∀k,0≤C k:=fun k=>fixedCompleted_nonneg a c k
  have hd:∀k,0≤d k:=fun k=>fixedResetSquare_nonneg _ _ _
  have hInc:∀k,C (k+1)=C k+d k:=fixedCompleted_step a c
  have hB:∀k<N,d k≤G:=fun k hk=>(fixedResetSquare_le_absMax _ _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_mono a (by omega)) 2) (by norm_num))
  have hPay:∀k<N,C (k+1)^r-C k^r≤H*(C k^(r-1)*d k+G^(r-1)*d k):=by
    intro k hk
    refine (power_increment_upper (hC k) (fixedCompleted_mono a c (Nat.le_succ _)) hr).trans ?_
    change r*C (k+1)^(r-1)*(C (k+1)-C k)≤_
    rw [hInc,add_sub_cancel_left,show H*(C k^(r-1)*d k+G^(r-1)*d k)=r*((2:ℝ)^(r-1)*(C k^(r-1)+G^(r-1)))*d k by unfold H;ring]
    apply mul_le_mul_of_nonneg_right _ (hd k)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (real_rpow_add_coarse (hC k) (hd k) (by linarith:0≤r-1)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (Real.rpow_le_rpow (hd k) (hB k hk) (by linarith)) _) (Real.rpow_nonneg (by norm_num) _))
  have hTel:∑k∈Finset.range N,(C (k+1)^r-C k^r)=C N^r:=by
    have h:=Finset.sum_range_sub (fun k=>C k^r) N
    change (∑k∈Finset.range N,(C (k+1)^r-C k^r))=C N^r-C 0^r at h
    rw [show C 0=0 from fixedCompleted_zero a c,Real.zero_rpow (by linarith:r≠0),sub_zero] at h
    exact h
  have hdSum:∑k∈Finset.range N,d k=C N:=by
    have h:∀J:ℕ,∑k∈Finset.range J,d k=C J:=by
      intro J
      induction J with
      | zero=>simp [C,fixedCompleted_zero]
      | succ J ih=>rw [Finset.sum_range_succ,ih,hInc]
    exact h N
  rw [←hTel]
  refine (Finset.sum_le_sum (fun k hk=>hPay k (Finset.mem_range.mp hk))).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,hdSum]
end
end R324
