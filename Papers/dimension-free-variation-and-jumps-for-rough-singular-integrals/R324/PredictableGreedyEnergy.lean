import R324.GreedyEnergy
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- Forward greedy held value, extends without changing the finite path
algorithm. -/
def heldValue (a:ℕ→ℝ)(lam:ℝ):ℕ→ℝ
  | 0=>a 0
  | k+1=>if lam < |a (k+1)-heldValue a lam k| then a (k+1) else heldValue a lam k

def pendingValue (a:ℕ→ℝ)(lam:ℝ)(k:ℕ):ℝ:=a k-heldValue a lam k

def completedEnergy (a:ℕ→ℝ)(lam:ℝ):ℕ→ℝ
  | 0=>0
  | k+1=>completedEnergy a lam k+
    if lam < |a (k+1)-heldValue a lam k| then (a (k+1)-heldValue a lam k)^2 else 0

def totalGreedyEnergy (a:ℕ→ℝ)(lam:ℝ)(k:ℕ):ℝ:=
  completedEnergy a lam k+(pendingValue a lam k)^2

lemma heldValue_error (a:ℕ→ℝ){lam:ℝ}(hlam:0≤lam)(k:ℕ):|pendingValue a lam k|≤lam:=by
  cases k with
  | zero=>simp [pendingValue,heldValue,hlam]
  | succ k=>
    simp only [pendingValue,heldValue]
    split_ifs with h
    · simp [hlam]
    · exact le_of_not_gt h

lemma completedEnergy_nonneg (a:ℕ→ℝ)(lam:ℝ)(k:ℕ):0≤completedEnergy a lam k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [completedEnergy]
    exact add_nonneg ih (by split_ifs <;> positivity)

lemma totalGreedyEnergy_nonneg (a:ℕ→ℝ)(lam:ℝ)(k:ℕ):0≤totalGreedyEnergy a lam k:=
  add_nonneg (completedEnergy_nonneg a lam k) (sq_nonneg _)

/-- Key predictable-energy identity: a reset merely moves the same square
from the pending account into the completed account. Thus the actual
greedy energy obeys a martingale square identity with predictable pending
value, without invoking any stopped-time black box. -/
theorem totalGreedyEnergy_step (a:ℕ→ℝ)(lam:ℝ)(k:ℕ):
    totalGreedyEnergy a lam (k+1)=totalGreedyEnergy a lam k+
      (a (k+1)-a k)^2+2*pendingValue a lam k*(a (k+1)-a k):=by
  unfold totalGreedyEnergy pendingValue
  simp only [completedEnergy,heldValue]
  split_ifs <;> ring

lemma totalGreedyEnergy_zero (a:ℕ→ℝ)(lam:ℝ):totalGreedyEnergy a lam 0=0:=by
  simp [totalGreedyEnergy,completedEnergy,pendingValue,heldValue]

lemma heldValue_finite_eq (a:ℕ→ℝ)(lam:ℝ){N k:ℕ}(hk:k≤N):
    heldValue a lam k=greedyApprox (fun i:Time N=>a i.val) lam ⟨k,by omega⟩:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [heldValue,greedyApprox_succ (hk:=hk),←ih (by omega)]
    simp only [Real.norm_eq_abs]

lemma completedEnergy_finite_eq (a:ℕ→ℝ)(lam:ℝ){N k:ℕ}(hk:k≤N):
    completedEnergy a lam k=greedyCompletedEnergy (fun i:Time N=>a i.val) lam k:=by
  let b:Time N→ℝ:=fun i=>a i.val
  induction k with
  | zero=>simp [completedEnergy,greedyCompletedEnergy]
  | succ k ih=>
    rw [completedEnergy,greedyCompletedEnergy,Finset.sum_range_succ,←greedyCompletedEnergy,
      ←ih (by omega),heldValue_finite_eq a lam (N:=N) (k:=k) (by omega)]
    change _+(if lam < |b ⟨k+1,by omega⟩-b (greedyIndex b lam k)| then _ else _) =
      _+(if greedyIndex b lam k≠greedyIndex b lam (k+1) then _ else _)
    have he:greedyIndex b lam k≠greedyIndex b lam (k+1) ↔
        lam < |b ⟨k+1,by omega⟩-b (greedyIndex b lam k)|:=by
      simp only [greedyIndex,dif_pos hk,Real.norm_eq_abs]
      split_ifs with h
      · simp only [h,iff_true]
        intro hEq
        have hb:=greedyIndex_le b lam k
        rw [hEq] at hb
        simp at hb
      · simp [h]
    by_cases h:lam < |b ⟨k+1,by omega⟩-b (greedyIndex b lam k)|
    · have hne:=he.mpr h
      rw [if_pos h,if_pos hne]
      have hG:greedyIndex b lam (k+1)=⟨k+1,by omega⟩:=Fin.ext (greedyIndex_advance b lam k hne).1
      rw [hG]
      rfl
    · rw [if_neg h,if_neg (mt he.mp h)]

theorem finiteJump_totalGreedyEnergy_bound (a:ℕ→ℝ){lam:ℝ}(hlam:0≤lam)(N:ℕ):
    lam^2*(finiteJumpCount (fun i:Time N=>a i.val) (2*lam):ℝ)≤totalGreedyEnergy a lam N:=by
  let b:Time N→ℝ:=fun i=>a i.val
  have hC:finiteJumpCount b (2*lam)≤(acceptedTimes b lam).card:=finiteJumpCount_le_greedyStops b hlam
  have hE:=greedyStops_energy_bound b hlam
  refine (mul_le_mul_of_nonneg_left (by exact_mod_cast hC) (sq_nonneg lam)).trans (hE.trans ?_)
  rw [←completedEnergy_finite_eq a lam (N:=N) (k:=N) le_rfl]
  unfold totalGreedyEnergy
  exact le_add_of_nonneg_right (sq_nonneg _)
end
end R324
