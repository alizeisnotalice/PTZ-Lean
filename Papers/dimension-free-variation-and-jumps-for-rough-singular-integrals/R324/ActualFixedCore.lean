import R324.ActualAdaptivePowerAlgebra
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000

def fixedHeld (a:ℕ→ℝ)(c:ℝ):ℕ→ℝ
  | 0=>a 0
  | k+1=>if c < |a (k+1)-fixedHeld a c k| then a (k+1) else fixedHeld a c k
def fixedPending (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=a k-fixedHeld a c k
def fixedResetSquare (a:ℕ→ℝ)(c:ℝ)(j:ℕ):ℝ:=
  if j=0 then 0 else if c < |a j-fixedHeld a c (j-1)| then
    (a j-fixedHeld a c (j-1))^2 else 0
def fixedCompletedEnergy (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=
  ∑j∈Finset.range (k+1),fixedResetSquare a c j
def fixedTotalEnergy (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=
  fixedCompletedEnergy a c k+(fixedPending a c k)^2
lemma fixedResetSquare_nonneg (a:ℕ→ℝ)(c:ℝ)(j:ℕ):0≤fixedResetSquare a c j:=by
  unfold fixedResetSquare
  split_ifs <;> positivity
lemma fixedCompleted_nonneg (a:ℕ→ℝ)(c:ℝ)(k:ℕ):0≤fixedCompletedEnergy a c k:=
  Finset.sum_nonneg (fun j _=>fixedResetSquare_nonneg _ _ _)
lemma fixedHeld_eq (a:ℕ→ℝ)(c:ℝ)(k:ℕ):fixedHeld a c k=heldValue a c k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [fixedHeld,heldValue,ih]
lemma fixedPending_eq (a:ℕ→ℝ)(c:ℝ)(k:ℕ):fixedPending a c k=pendingValue a c k:=by
  unfold fixedPending pendingValue;rw [fixedHeld_eq]
lemma fixedCompleted_eq (a:ℕ→ℝ)(c:ℝ)(k:ℕ):fixedCompletedEnergy a c k=completedEnergy a c k:=by
  induction k with
  | zero=>simp [fixedCompletedEnergy,fixedResetSquare,completedEnergy]
  | succ k ih=>
    unfold fixedCompletedEnergy
    rw [Finset.sum_range_succ,←fixedCompletedEnergy,ih,completedEnergy,fixedResetSquare,if_neg (by omega),Nat.add_sub_cancel,fixedHeld_eq]
lemma fixedTotal_eq (a:ℕ→ℝ)(c:ℝ)(k:ℕ):fixedTotalEnergy a c k=totalGreedyEnergy a c k:=by
  unfold fixedTotalEnergy totalGreedyEnergy;rw [fixedCompleted_eq,fixedPending_eq]
lemma fixedTotalEnergy_step (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    fixedTotalEnergy a c (k+1)=fixedTotalEnergy a c k+(a (k+1)-a k)^2+2*fixedPending a c k*(a (k+1)-a k):=by
  simp_rw [fixedTotal_eq,fixedPending_eq];exact totalGreedyEnergy_step _ _ _
lemma fixedHeld_bound (a:ℕ→ℝ)(c:ℝ)(k:ℕ):|fixedHeld a c k|≤runningAbsMax a k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    unfold fixedHeld
    split_ifs
    · exact runningAbsMax_ge _ le_rfl
    · exact ih.trans (runningAbsMax_mono _ (Nat.le_succ _))
lemma fixedPending_bound (a:ℕ→ℝ){c:ℝ}(hc:0≤c)(k:ℕ):|fixedPending a c k|≤2*runningAbsMax a k:=
  (abs_sub _ _).trans (by linarith [runningAbsMax_ge a (show k≤k from le_rfl),fixedHeld_bound a c k])
variable {X:Type*}[MeasurableSpace X]{f:ℕ→X→ℝ}
lemma fixedHeld_measurable (hm:∀k,Measurable (f k))(c:ℝ)(k:ℕ):
    Measurable (fun x=>fixedHeld (fun j=>f j x) c k):=by
  simp_rw [fixedHeld_eq];exact heldValue_measurable hm c k
lemma fixedPending_measurable (hm:∀k,Measurable (f k))(c:ℝ)(k:ℕ):
    Measurable (fun x=>fixedPending (fun j=>f j x) c k):=by
  simp_rw [fixedPending_eq];exact pendingValue_measurable hm c k
lemma fixedResetSquare_measurable (hm:∀k,Measurable (f k))(c:ℝ)(j:ℕ):
    Measurable (fun x=>fixedResetSquare (fun i=>f i x) c j):=by
  unfold fixedResetSquare
  split_ifs
  · exact measurable_const
  · exact Measurable.ite (measurableSet_lt measurable_const ((hm j).sub (fixedHeld_measurable hm c (j-1))).abs)
      (((hm j).sub (fixedHeld_measurable hm c (j-1))).pow_const 2) measurable_const
lemma fixedCompletedEnergy_measurable (hm:∀k,Measurable (f k))(c:ℝ)(N:ℕ):
    Measurable (fun x=>fixedCompletedEnergy (fun i=>f i x) c N):=
  Finset.measurable_sum _ (fun j _=>fixedResetSquare_measurable hm c j)
lemma fixedHeld_prefix_congr {a b:ℕ→ℝ}(c:ℝ)(k:ℕ)(h:∀j≤k,a j=b j):
    fixedHeld a c k=fixedHeld b c k:=by simp_rw [fixedHeld_eq];exact heldValue_prefix_congr c k h
lemma fixedPending_prefix_congr {a b:ℕ→ℝ}(c:ℝ)(k:ℕ)(h:∀j≤k,a j=b j):
    fixedPending a c k=fixedPending b c k:=by simp_rw [fixedPending_eq];exact pendingValue_prefix_congr c k h
end
end R324
