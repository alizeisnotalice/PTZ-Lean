import R324.ActualPowerBregman
import R324.ActualAdaptivePowerAlgebra
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000

def adaptiveBregmanReset (a:ℕ→ℝ)(c p:ℝ)(j:ℕ):ℝ:=
  if j=0 then 0 else if c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)| then
    powerBregman p (adaptiveHeld a c (j-1)) (a j) else 0
def adaptiveBregmanCompleted (a:ℕ→ℝ)(c p:ℝ)(N:ℕ):ℝ:=
  ∑j∈Finset.range (N+1),adaptiveBregmanReset a c p j
def adaptiveBregmanTotal (a:ℕ→ℝ)(c p:ℝ)(N:ℕ):ℝ:=
  adaptiveBregmanCompleted a c p N+powerBregman p (adaptiveHeld a c N) (a N)

lemma adaptiveBregmanReset_nonneg (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(j:ℕ):0≤adaptiveBregmanReset a c p j:=by
  unfold adaptiveBregmanReset
  split_ifs <;> first | exact le_rfl | exact powerBregman_nonneg hp _ _
lemma adaptiveBregmanTotal_nonneg (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(N:ℕ):0≤adaptiveBregmanTotal a c p N:=
  add_nonneg (Finset.sum_nonneg (fun j _=>adaptiveBregmanReset_nonneg a c hp j)) (powerBregman_nonneg hp _ _)
lemma adaptiveBregmanTotal_zero (a:ℕ→ℝ)(c p:ℝ):adaptiveBregmanTotal a c p 0=0:=by
  simp [adaptiveBregmanTotal,adaptiveBregmanCompleted,adaptiveBregmanReset,powerBregman,adaptiveHeld]
lemma adaptiveBregmanTotal_step (a:ℕ→ℝ)(c p:ℝ)(k:ℕ):
    adaptiveBregmanTotal a c p (k+1)=adaptiveBregmanTotal a c p k+
      (powerPhi p (a (k+1))-powerPhi p (a k))-powerGrad p (adaptiveHeld a c k)*(a (k+1)-a k):=by
  unfold adaptiveBregmanTotal adaptiveBregmanCompleted
  rw [Finset.sum_range_succ,adaptiveBregmanReset,if_neg (by omega),Nat.add_sub_cancel]
  rw [adaptiveHeld]
  split_ifs <;> unfold powerBregman <;> ring

lemma adaptiveCompleted_le_absMax (a:ℕ→ℝ)(c:ℝ)(N:ℕ):
    adaptiveCompletedEnergy a c N≤(N+1:ℝ)*(4*(runningAbsMax a N)^2):=by
  unfold adaptiveCompletedEnergy
  refine (Finset.sum_le_sum (g:=fun (_:ℕ)=>4*(runningAbsMax a N)^2) fun j hj=>?_).trans_eq ?_
  · exact (adaptiveResetSquare_le_absMax _ _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_mono a (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) 2) (by norm_num))
  · simp [Finset.sum_const,nsmul_eq_mul]

lemma adaptive_completed_lt_two_budget (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(hp2:p≤2)(N:ℕ):
    (runningAbsMax a N)^(p-2)*adaptiveCompletedEnergy a c N≤
      (2/(p*(p-1)))*adaptiveBregmanTotal a c p N:=by
  let G:=runningAbsMax a N
  have hG0:0≤G:=runningAbsMax_nonneg _ _
  have hP:0<p*(p-1):=mul_pos (by linarith) (by linarith)
  rcases eq_or_lt_of_le hG0 with hz|hG
  · have hC:adaptiveCompletedEnergy a c N=0:=le_antisymm (by
        have hh:=adaptiveCompleted_le_absMax a c N
        change adaptiveCompletedEnergy a c N≤(N+1:ℝ)*(4*G^2) at hh
        rw [←hz] at hh
        simpa using hh) (adaptiveCompleted_nonneg _ _ _)
    rw [hC,mul_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (hP.le)) (adaptiveBregmanTotal_nonneg _ _ hp _)
  have hK:∀j≤N,(1/2:ℝ)*lowerPowerCurvature p G*adaptiveResetSquare a c j≤adaptiveBregmanReset a c p j:=by
    intro j hj
    unfold adaptiveResetSquare adaptiveBregmanReset
    by_cases hj0:j=0
    · simp [hj0]
    · rw [if_neg hj0,if_neg hj0]
      split_ifs with hr
      · exact powerBregman_strong_lower hp hp2 hG ((adaptiveHeld_bound a c (j-1)).trans (runningAbsMax_mono a (by omega))) (runningAbsMax_ge a hj)
      · simp
  have hS:(1/2:ℝ)*lowerPowerCurvature p G*adaptiveCompletedEnergy a c N≤adaptiveBregmanCompleted a c p N:=by
    unfold adaptiveCompletedEnergy adaptiveBregmanCompleted
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj=>hK j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hE:=hS.trans (show adaptiveBregmanCompleted a c p N≤adaptiveBregmanTotal a c p N from
    le_add_of_nonneg_right (powerBregman_nonneg hp _ _))
  unfold lowerPowerCurvature at hE
  change G^(p-2)*adaptiveCompletedEnergy a c N≤_
  calc
    _=(2/(p*(p-1)))*((1/2:ℝ)*(p*(p-1)*G^(p-2))*adaptiveCompletedEnergy a c N):=by field_simp [hP.ne'];ring
    _≤_:=mul_le_mul_of_nonneg_left hE (by positivity)

lemma adaptive_completed_power_lt_two_bound (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(hp2:p≤2)(N:ℕ):
    (adaptiveCompletedEnergy a c N)^(p/2)≤
      (2/(p*(p-1)))*adaptiveBregmanTotal a c p N+(runningAbsMax a N)^p:=by
  let G:=runningAbsMax a N
  let C:=adaptiveCompletedEnergy a c N
  have hG0:0≤G:=runningAbsMax_nonneg _ _
  have hC:0≤C:=adaptiveCompleted_nonneg _ _ _
  have hP:0<p:=by linarith
  have h1:0≤p/2:=by positivity
  have h2:0≤1-p/2:=by linarith
  rcases eq_or_lt_of_le hG0 with hz|hG
  · have hh:=adaptiveCompleted_le_absMax a c N
    change C≤(N+1:ℝ)*(4*G^2) at hh
    have hC0:C=0:=le_antisymm (by simpa [←hz] using hh) hC
    change C^(p/2)≤_
    rw [hC0,Real.zero_rpow (ne_of_gt (div_pos hP (by norm_num)))]
    exact add_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hP.le (by linarith))) (adaptiveBregmanTotal_nonneg _ _ hp _)) (Real.rpow_nonneg hG0 _)
  let Z:=G^(p-2)*C
  have hZ:0≤Z:=mul_nonneg (Real.rpow_nonneg hG0 _) hC
  have he:C^(p/2)=Z^(p/2)*(G^p)^(1-p/2):=by
    unfold Z
    rw [Real.mul_rpow (Real.rpow_nonneg hG0 _) hC,←Real.rpow_mul hG0,←Real.rpow_mul hG0]
    rw [mul_comm (G^((p-2)*(p/2))) (C^(p/2)),mul_assoc,←Real.rpow_add hG]
    rw [show (p-2)*(p/2)+p*(1-p/2)=0 by ring,Real.rpow_zero,mul_one]
  change C^(p/2)≤_
  rw [he]
  calc
    _≤(Z+G^p)^(p/2)*(Z+G^p)^(1-p/2):=mul_le_mul
      (Real.rpow_le_rpow hZ (le_add_of_nonneg_right (Real.rpow_nonneg hG0 _)) h1)
      (Real.rpow_le_rpow (Real.rpow_nonneg hG0 _) (le_add_of_nonneg_left hZ) h2)
      (Real.rpow_nonneg (Real.rpow_nonneg hG0 _) _) (Real.rpow_nonneg (add_nonneg hZ (Real.rpow_nonneg hG0 _)) _)
    _=(Z+G^p)^(p/2+(1-p/2)):=(Real.rpow_add_of_nonneg (add_nonneg hZ (Real.rpow_nonneg hG0 _)) h1 h2).symm
    _=Z+G^p:=by rw [show p/2+(1-p/2)=1 by ring,Real.rpow_one]
    _≤_:=add_le_add_right (adaptive_completed_lt_two_budget a c hp hp2 N) _
end
end R324
