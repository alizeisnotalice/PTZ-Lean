import R324.ActualPowerBregman
import R324.ActualFixedPowerAlgebra
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000

def fixedBregmanReset (a:ℕ→ℝ)(c p:ℝ)(j:ℕ):ℝ:=
  if j=0 then 0 else if c < |a j-fixedHeld a c (j-1)| then
    powerBregman p (fixedHeld a c (j-1)) (a j) else 0
def fixedBregmanCompleted (a:ℕ→ℝ)(c p:ℝ)(N:ℕ):ℝ:=
  ∑j∈Finset.range (N+1),fixedBregmanReset a c p j
def fixedBregmanTotal (a:ℕ→ℝ)(c p:ℝ)(N:ℕ):ℝ:=
  fixedBregmanCompleted a c p N+powerBregman p (fixedHeld a c N) (a N)

lemma fixedBregmanReset_nonneg (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(j:ℕ):0≤fixedBregmanReset a c p j:=by
  unfold fixedBregmanReset
  split_ifs <;> first | exact le_rfl | exact powerBregman_nonneg hp _ _
lemma fixedBregmanTotal_nonneg (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(N:ℕ):0≤fixedBregmanTotal a c p N:=
  add_nonneg (Finset.sum_nonneg (fun j _=>fixedBregmanReset_nonneg a c hp j)) (powerBregman_nonneg hp _ _)
lemma fixedBregmanTotal_zero (a:ℕ→ℝ)(c p:ℝ):fixedBregmanTotal a c p 0=0:=by
  simp [fixedBregmanTotal,fixedBregmanCompleted,fixedBregmanReset,powerBregman,fixedHeld]
lemma fixedBregmanTotal_step (a:ℕ→ℝ)(c p:ℝ)(k:ℕ):
    fixedBregmanTotal a c p (k+1)=fixedBregmanTotal a c p k+
      (powerPhi p (a (k+1))-powerPhi p (a k))-powerGrad p (fixedHeld a c k)*(a (k+1)-a k):=by
  unfold fixedBregmanTotal fixedBregmanCompleted
  rw [Finset.sum_range_succ,fixedBregmanReset,if_neg (by omega),Nat.add_sub_cancel]
  rw [fixedHeld]
  split_ifs <;> unfold powerBregman <;> ring

lemma fixedCompleted_le_absMax (a:ℕ→ℝ)(c:ℝ)(N:ℕ):
    fixedCompletedEnergy a c N≤(N+1:ℝ)*(4*(runningAbsMax a N)^2):=by
  unfold fixedCompletedEnergy
  refine (Finset.sum_le_sum (g:=fun (_:ℕ)=>4*(runningAbsMax a N)^2) fun j hj=>?_).trans_eq ?_
  · exact (fixedResetSquare_le_absMax _ _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_mono a (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) 2) (by norm_num))
  · simp [Finset.sum_const,nsmul_eq_mul]

lemma fixed_completed_lt_two_budget (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(hp2:p≤2)(N:ℕ):
    (runningAbsMax a N)^(p-2)*fixedCompletedEnergy a c N≤
      (2/(p*(p-1)))*fixedBregmanTotal a c p N:=by
  let G:=runningAbsMax a N
  have hG0:0≤G:=runningAbsMax_nonneg _ _
  have hP:0<p*(p-1):=mul_pos (by linarith) (by linarith)
  rcases eq_or_lt_of_le hG0 with hz|hG
  · have hC:fixedCompletedEnergy a c N=0:=le_antisymm (by
        have hh:=fixedCompleted_le_absMax a c N
        change fixedCompletedEnergy a c N≤(N+1:ℝ)*(4*G^2) at hh
        rw [←hz] at hh
        simpa using hh) (fixedCompleted_nonneg _ _ _)
    rw [hC,mul_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (hP.le)) (fixedBregmanTotal_nonneg _ _ hp _)
  have hK:∀j≤N,(1/2:ℝ)*lowerPowerCurvature p G*fixedResetSquare a c j≤fixedBregmanReset a c p j:=by
    intro j hj
    unfold fixedResetSquare fixedBregmanReset
    by_cases hj0:j=0
    · simp [hj0]
    · rw [if_neg hj0,if_neg hj0]
      split_ifs with hr
      · exact powerBregman_strong_lower hp hp2 hG ((fixedHeld_bound a c (j-1)).trans (runningAbsMax_mono a (by omega))) (runningAbsMax_ge a hj)
      · simp
  have hS:(1/2:ℝ)*lowerPowerCurvature p G*fixedCompletedEnergy a c N≤fixedBregmanCompleted a c p N:=by
    unfold fixedCompletedEnergy fixedBregmanCompleted
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj=>hK j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hE:=hS.trans (show fixedBregmanCompleted a c p N≤fixedBregmanTotal a c p N from
    le_add_of_nonneg_right (powerBregman_nonneg hp _ _))
  unfold lowerPowerCurvature at hE
  change G^(p-2)*fixedCompletedEnergy a c N≤_
  calc
    _=(2/(p*(p-1)))*((1/2:ℝ)*(p*(p-1)*G^(p-2))*fixedCompletedEnergy a c N):=by field_simp [hP.ne'];ring
    _≤_:=mul_le_mul_of_nonneg_left hE (by positivity)

lemma fixed_completed_power_lt_two_bound (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(hp2:p≤2)(N:ℕ):
    (fixedCompletedEnergy a c N)^(p/2)≤
      (2/(p*(p-1)))*fixedBregmanTotal a c p N+(runningAbsMax a N)^p:=by
  let G:=runningAbsMax a N
  let C:=fixedCompletedEnergy a c N
  have hG0:0≤G:=runningAbsMax_nonneg _ _
  have hC:0≤C:=fixedCompleted_nonneg _ _ _
  have hP:0<p:=by linarith
  have h1:0≤p/2:=by positivity
  have h2:0≤1-p/2:=by linarith
  rcases eq_or_lt_of_le hG0 with hz|hG
  · have hh:=fixedCompleted_le_absMax a c N
    change C≤(N+1:ℝ)*(4*G^2) at hh
    have hC0:C=0:=le_antisymm (by simpa [←hz] using hh) hC
    change C^(p/2)≤_
    rw [hC0,Real.zero_rpow (ne_of_gt (div_pos hP (by norm_num)))]
    exact add_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hP.le (by linarith))) (fixedBregmanTotal_nonneg _ _ hp _)) (Real.rpow_nonneg hG0 _)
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
    _≤_:=add_le_add_right (fixed_completed_lt_two_budget a c hp hp2 N) _
end
end R324
