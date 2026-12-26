import R324.ActualHeatMaxLp
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

lemma adaptiveCompleted_zero (a:ℕ→ℝ)(c:ℝ):adaptiveCompletedEnergy a c 0=0:=by simp [adaptiveCompletedEnergy,adaptiveResetSquare]
lemma adaptiveCompleted_step (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    adaptiveCompletedEnergy a c (k+1)=adaptiveCompletedEnergy a c k+adaptiveResetSquare a c (k+1):=by
  unfold adaptiveCompletedEnergy
  rw [Finset.sum_range_succ]
lemma adaptiveCompleted_mono (a:ℕ→ℝ)(c:ℝ):Monotone (adaptiveCompletedEnergy a c):=
  monotone_nat_of_le_succ (fun k=>by rw [adaptiveCompleted_step];exact le_add_of_nonneg_right (adaptiveResetSquare_nonneg _ _ _))
lemma adaptiveResetSquare_le_absMax (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    adaptiveResetSquare a c k≤4*(runningAbsMax a k)^2:=by
  unfold adaptiveResetSquare
  split_ifs with hj hr
  · positivity
  · have hB:|a k-adaptiveHeld a c (k-1)|≤2*runningAbsMax a k:=
      (abs_sub _ _).trans (by linarith [runningAbsMax_ge a (show k≤k from le_rfl),
        (adaptiveHeld_bound a c (k-1)).trans (runningAbsMax_mono a (Nat.sub_le _ _))])
    have h:=pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [sq_abs] at h
    nlinarith only [h]
  · positivity
lemma adaptiveWeight_increment_pending_zero (a:ℕ→ℝ)(c r:ℝ)(k:ℕ):
    ((adaptiveCompletedEnergy a c (k+1))^(r-1)-(adaptiveCompletedEnergy a c k)^(r-1))*
      (adaptivePending a c (k+1))^2=0:=by
  by_cases h:c*runningAbsMax a (k+1) < |a (k+1)-adaptiveHeld a c k|
  · rw [adaptivePending,adaptiveHeld,if_pos h,sub_self,zero_pow (by norm_num:2≠0),mul_zero]
  · rw [adaptiveCompleted_step]
    have he:adaptiveResetSquare a c (k+1)=0:=by unfold adaptiveResetSquare;rw [if_neg (by omega),Nat.add_sub_cancel,if_neg h]
    rw [he,add_zero,sub_self,zero_mul]

/-- Literal predictable weighted completed-energy payment; exact
compensation term vanishes whenever a new adaptive reset occurs. -/
lemma adaptive_weighted_completed_le_total (a:ℕ→ℝ)(c r:ℝ)(N:ℕ):
    (∑k∈Finset.range N,(adaptiveCompletedEnergy a c k)^(r-1)*adaptiveResetSquare a c (k+1))≤
    ∑k∈Finset.range N,(adaptiveCompletedEnergy a c k)^(r-1)*
      (adaptiveTotalEnergy a c (k+1)-adaptiveTotalEnergy a c k):=by
  let w:=fun k=>(adaptiveCompletedEnergy a c k)^(r-1)
  let H:=fun k=>w k*(adaptivePending a c k)^2
  have hIdentity:∀k,w k*(adaptiveTotalEnergy a c (k+1)-adaptiveTotalEnergy a c k)=
      w k*adaptiveResetSquare a c (k+1)+(H (k+1)-H k):=by
    intro k
    unfold adaptiveTotalEnergy H
    rw [adaptiveCompleted_step]
    have h:=adaptiveWeight_increment_pending_zero a c r k
    change (w (k+1)-w k)*(adaptivePending a c (k+1))^2=0 at h
    rw [sub_mul] at h
    ring_nf at h ⊢
    linarith only [h]
  change (∑k∈Finset.range N,w k*adaptiveResetSquare a c (k+1))≤∑k∈Finset.range N,w k*(adaptiveTotalEnergy a c (k+1)-adaptiveTotalEnergy a c k)
  simp_rw [hIdentity,Finset.sum_add_distrib]
  have hTel:∑k∈Finset.range N,(H (k+1)-H k)=H N-H 0:=Finset.sum_range_sub H N
  have h0:H 0=0:=by unfold H; simp [adaptivePending,adaptiveHeld]
  rw [hTel,h0,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (adaptiveCompleted_nonneg _ _ _) _) (sq_nonneg _))

lemma weighted_increasing_square_payment (w a:ℕ→ℝ)(hw:Monotone w)(hw0:∀k,0≤w k)(N:ℕ):
    (∑k∈Finset.range N,w k*((a (k+1))^2-(a k)^2))≤w N*(a N)^2:=by
  induction N with
  | zero=>simp only [Finset.range_zero,Finset.sum_empty];exact mul_nonneg (hw0 _) (sq_nonneg _)
  | succ k ih=>
    rw [Finset.sum_range_succ]
    refine (add_le_add_right ih _).trans ?_
    calc
      _=w k*(a (k+1))^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (hw (Nat.le_succ _)) (sq_nonneg _)

lemma power_increment_upper {a b r:ℝ}(ha:0≤a)(hb:a≤b)(hr:1<r):
    b^r-a^r≤r*b^(r-1)*(b-a):=by
  have hb0:=ha.trans hb
  have hr0:0<r:=by linarith
  have hrr:0<r-1:=by linarith
  have hY:=Real.young_inequality_of_nonneg ha (Real.rpow_nonneg hb0 (r-1)) (Real.HolderConjugate.conjExponent hr)
  rw [←Real.rpow_mul hb0,Real.conjExponent,show (r-1)*(r/(r-1))=r by field_simp [hrr.ne']] at hY
  have hbPow:b^(r-1)*b=b^r:=by
    calc
      _=b^(r-1)*b^(1:ℝ):=by rw [Real.rpow_one]
      _=b^(r-1+1):=(Real.rpow_add_of_nonneg hb0 hrr.le (by norm_num)).symm
      _=_:=by congr 1;ring
  have h1:a*b^(r-1)*r≤a^r+(r-1)*b^r:=by
    have hh:=mul_le_mul_of_nonneg_right hY hr0.le
    field_simp at hh ⊢
    nlinarith
  conv_rhs=>rw [mul_sub,show r*b^(r-1)*b=r*(b^(r-1)*b) by ring,hbPow]
  nlinarith only [h1]

lemma real_rpow_add_coarse {a b r:ℝ}(ha:0≤a)(hb:0≤b)(hr:0≤r):
    (a+b)^r≤(2:ℝ)^r*(a^r+b^r):=by
  have h:a+b≤2*max a b:=by linarith [le_max_left a b,le_max_right a b]
  refine (Real.rpow_le_rpow (add_nonneg ha hb) h hr).trans ?_
  rw [Real.mul_rpow (by norm_num) (ha.trans (le_max_left _ _))]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  rcases le_total a b with h|h
  · rw [max_eq_right h];exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
  · rw [max_eq_left h];exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)

lemma adaptive_completed_power_budget (a:ℕ→ℝ)(c:ℝ){r:ℝ}(hr:1<r)(N:ℕ):
    (adaptiveCompletedEnergy a c N)^r≤r*(2:ℝ)^(r-1)*
      ((∑k∈Finset.range N,(adaptiveCompletedEnergy a c k)^(r-1)*adaptiveResetSquare a c (k+1))+
      (4*(runningAbsMax a N)^2)^(r-1)*adaptiveCompletedEnergy a c N):=by
  let C:=adaptiveCompletedEnergy a c
  let d:=fun k=>adaptiveResetSquare a c (k+1)
  let G:=4*(runningAbsMax a N)^2
  let H:=r*(2:ℝ)^(r-1)
  have hH:0≤H:=by unfold H;positivity
  have hC:∀k,0≤C k:=fun k=>adaptiveCompleted_nonneg a c k
  have hd:∀k,0≤d k:=fun k=>adaptiveResetSquare_nonneg _ _ _
  have hInc:∀k,C (k+1)=C k+d k:=adaptiveCompleted_step a c
  have hB:∀k<N,d k≤G:=fun k hk=>(adaptiveResetSquare_le_absMax _ _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_mono a (by omega)) 2) (by norm_num))
  have hPay:∀k<N,C (k+1)^r-C k^r≤H*(C k^(r-1)*d k+G^(r-1)*d k):=by
    intro k hk
    refine (power_increment_upper (hC k) (adaptiveCompleted_mono a c (Nat.le_succ _)) hr).trans ?_
    change r*C (k+1)^(r-1)*(C (k+1)-C k)≤_
    rw [hInc,add_sub_cancel_left,show H*(C k^(r-1)*d k+G^(r-1)*d k)=r*((2:ℝ)^(r-1)*(C k^(r-1)+G^(r-1)))*d k by unfold H;ring]
    apply mul_le_mul_of_nonneg_right _ (hd k)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (real_rpow_add_coarse (hC k) (hd k) (by linarith:0≤r-1)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (Real.rpow_le_rpow (hd k) (hB k hk) (by linarith)) _) (Real.rpow_nonneg (by norm_num) _))
  have hTel:∑k∈Finset.range N,(C (k+1)^r-C k^r)=C N^r:=by
    have h:=Finset.sum_range_sub (fun k=>C k^r) N
    change (∑k∈Finset.range N,(C (k+1)^r-C k^r))=C N^r-C 0^r at h
    rw [show C 0=0 from adaptiveCompleted_zero a c,Real.zero_rpow (by linarith:r≠0),sub_zero] at h
    exact h
  have hdSum:∑k∈Finset.range N,d k=C N:=by
    have h:∀J:ℕ,∑k∈Finset.range J,d k=C J:=by
      intro J
      induction J with
      | zero=>simp [C,adaptiveCompleted_zero]
      | succ J ih=>rw [Finset.sum_range_succ,ih,hInc]
    exact h N
  rw [←hTel]
  refine (Finset.sum_le_sum (fun k hk=>hPay k (Finset.mem_range.mp hk))).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,hdSum]
end
end R324
