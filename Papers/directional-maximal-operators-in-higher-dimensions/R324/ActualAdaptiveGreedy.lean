import R324.ActualPredictableMaxL2
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def adaptiveHeld (a:ℕ→ℝ)(c:ℝ):ℕ→ℝ
  | 0=>a 0
  | k+1=>if c*runningAbsMax a (k+1) < |a (k+1)-adaptiveHeld a c k| then a (k+1) else adaptiveHeld a c k
def adaptivePending (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=a k-adaptiveHeld a c k
def adaptiveResetSquare (a:ℕ→ℝ)(c:ℝ)(j:ℕ):ℝ:=
  if j=0 then 0 else if c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)| then
    (a j-adaptiveHeld a c (j-1))^2 else 0
def adaptiveCompletedEnergy (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=
  ∑j∈Finset.range (k+1),adaptiveResetSquare a c j
def adaptiveTotalEnergy (a:ℕ→ℝ)(c:ℝ)(k:ℕ):ℝ:=
  adaptiveCompletedEnergy a c k+(adaptivePending a c k)^2
lemma adaptiveResetSquare_nonneg (a:ℕ→ℝ)(c:ℝ)(j:ℕ):0≤adaptiveResetSquare a c j:=by
  unfold adaptiveResetSquare
  split_ifs <;> positivity
lemma adaptiveCompleted_nonneg (a:ℕ→ℝ)(c:ℝ)(k:ℕ):0≤adaptiveCompletedEnergy a c k:=
  Finset.sum_nonneg (fun j _=>adaptiveResetSquare_nonneg _ _ _)

lemma runningAbsMax_mono (a:ℕ→ℝ):Monotone (runningAbsMax a):=
  monotone_nat_of_le_succ (fun k=>le_max_left _ _)
lemma runningAbsMax_attained (a:ℕ→ℝ)(k:ℕ):∃j≤k,|a j|=runningAbsMax a k:=by
  induction k with
  | zero=>exact ⟨0,le_rfl,rfl⟩
  | succ k ih=>
    rcases le_total (runningAbsMax a k) |a (k+1)| with h|h
    · exact ⟨k+1,le_rfl,(max_eq_right h).symm⟩
    · obtain ⟨j,hj,he⟩:=ih
      exact ⟨j,hj.trans (Nat.le_succ _),he.trans (max_eq_left h).symm⟩
lemma adaptivePending_bound (a:ℕ→ℝ){c:ℝ}(hc:0≤c)(k:ℕ):
    |adaptivePending a c k| ≤ c*runningAbsMax a k:=by
  cases k with
  | zero=>simp [adaptivePending,adaptiveHeld,runningAbsMax];positivity
  | succ k=>
    unfold adaptivePending adaptiveHeld
    split_ifs with h
    · rw [sub_self,abs_zero];exact mul_nonneg hc (runningAbsMax_nonneg _ _)
    · exact le_of_not_gt h
lemma adaptiveHeld_origin (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    ∃j≤k,adaptiveHeld a c k=a j∧(j=0∨c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)|):=by
  induction k with
  | zero=>exact ⟨0,le_rfl,rfl,Or.inl rfl⟩
  | succ k ih=>
    rw [show adaptiveHeld a c (k+1)=(if c*runningAbsMax a (k+1) < |a (k+1)-adaptiveHeld a c k| then a (k+1) else adaptiveHeld a c k) from rfl]
    split_ifs with h
    · exact ⟨k+1,le_rfl,rfl,Or.inr (by simpa using h)⟩
    · obtain ⟨j,hj,he,hr⟩:=ih
      exact ⟨j,hj.trans (Nat.le_succ _),he,hr⟩
lemma adaptiveHeld_bound (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    |adaptiveHeld a c k| ≤ runningAbsMax a k:=by
  obtain ⟨j,hj,he,_⟩:=adaptiveHeld_origin a c k
  rw [he]
  exact runningAbsMax_ge _ hj
lemma adaptiveHeld_same_without_reset (a:ℕ→ℝ)(c:ℝ){s t:ℕ}(hst:s≤t)
    (hNo:∀j,s<j→j≤t→|a j-adaptiveHeld a c (j-1)| ≤ c*runningAbsMax a j):
    adaptiveHeld a c t=adaptiveHeld a c s:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hst
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [show s+(k+1)=s+k+1 by omega,adaptiveHeld]
    rw [if_neg (not_lt_of_ge (by simpa using hNo (s+k+1) (by omega) (by omega)))]
    exact ih (by omega) (fun j hj hJ=>hNo j hj (by omega))

/-- Crucial self-normalized reset receiver. A physical jump d between s,t,
strictly above twice its relative threshold c G_t, forces a reset in
(s,t] with both sufficient magnitude and running maximum ≥ G_t/2. -/
lemma adaptive_jump_receive (a:ℕ→ℝ){c:ℝ}(hc:0<c)(hc1:c≤1/4)
    {s t:ℕ}(hst:s<t)(hJump:2*c*runningAbsMax a t < |a t-a s|):
    ∃j,s<j∧j≤t∧runningAbsMax a t/2≤runningAbsMax a j∧
      c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)|:=by
  have hExists:∃j,s<j∧j≤t∧c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)|:=by
    by_contra h
    push_neg at h
    have he:=adaptiveHeld_same_without_reset a c hst.le (fun j hj ht=>h j hj ht)
    have hA:|a t-a s| ≤ |adaptivePending a c t|+|adaptivePending a c s|:=by
      unfold adaptivePending
      rw [←he]
      have he':a t-a s=(a t-adaptiveHeld a c t)-(a s-adaptiveHeld a c t):=by ring
      rw [he']
      exact abs_sub _ _
    have hh:|a t-a s| ≤ 2*c*runningAbsMax a t:=by
      have h1:=adaptivePending_bound a hc.le t
      have h2:|adaptivePending a c s| ≤ c*runningAbsMax a t:=(adaptivePending_bound a hc.le s).trans
        (mul_le_mul_of_nonneg_left (runningAbsMax_mono a hst.le) hc.le)
      linarith only [hA,h1,h2]
    exact (not_le_of_gt hJump) hh
  by_cases hG:runningAbsMax a t/2≤runningAbsMax a s
  · obtain ⟨j,hj,ht,hr⟩:=hExists
    exact ⟨j,hj,ht,hG.trans (runningAbsMax_mono a hj.le),hr⟩
  · obtain ⟨v,hv,he⟩:=runningAbsMax_attained a t
    have hvs:s<v:=by
      by_cases h:s<v
      · exact h
      · exfalso
        have hh:=runningAbsMax_ge a (le_of_not_gt h)
        rw [he] at hh
        exact (not_le_of_gt (lt_of_not_ge hG)) ((by linarith [runningAbsMax_nonneg a t]:runningAbsMax a t/2≤runningAbsMax a t).trans hh)
    obtain ⟨j,hj,hHeld,hReset⟩:=adaptiveHeld_origin a c v
    have hH:runningAbsMax a t ≤ |adaptiveHeld a c v|+|adaptivePending a c v|:=by
      rw [←he]
      unfold adaptivePending
      have hh:=abs_add (a v-adaptiveHeld a c v) (adaptiveHeld a c v)
      rw [sub_add_cancel] at hh
      linarith only [hh]
    have hP:|adaptivePending a c v| ≤ c*runningAbsMax a t:=(adaptivePending_bound a hc.le v).trans
      (mul_le_mul_of_nonneg_left (runningAbsMax_mono a hv) hc.le)
    have hGpos:0<runningAbsMax a t:=lt_of_le_of_ne (runningAbsMax_nonneg _ _) (by
      intro h;rw [←h] at hG;exact hG (by linarith [runningAbsMax_nonneg a s]))
    have hLarge:runningAbsMax a t/2 < |a j|:=by
      rw [hHeld] at hH
      nlinarith only [hH,hP,hc1,hGpos,mul_le_mul_of_nonneg_right hc1 hGpos.le]
    have hjs:s<j:=by
      by_cases h:s<j
      · exact h
      · exfalso
        exact (not_le_of_gt hLarge) ((runningAbsMax_ge a (le_of_not_gt h)).trans (le_of_lt (lt_of_not_ge hG)))
    have hr:c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)|:=hReset.resolve_left (by omega)
    exact ⟨j,hjs,hj.trans hv,hLarge.le.trans (runningAbsMax_ge a le_rfl),hr⟩

lemma adaptiveTotalEnergy_step (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    adaptiveTotalEnergy a c (k+1)=adaptiveTotalEnergy a c k+(a (k+1)-a k)^2+
      2*adaptivePending a c k*(a (k+1)-a k):=by
  unfold adaptiveTotalEnergy adaptiveCompletedEnergy
  rw [Finset.sum_range_succ]
  simp only [adaptivePending]
  have hE:adaptiveResetSquare a c (k+1)=if c*runningAbsMax a (k+1) < |a (k+1)-adaptiveHeld a c k| then (a (k+1)-adaptiveHeld a c k)^2 else 0:=by
    simp only [adaptiveResetSquare,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
  rw [hE,adaptiveHeld]
  split_ifs <;> ring
lemma adaptiveTotalEnergy_zero (a:ℕ→ℝ)(c:ℝ):adaptiveTotalEnergy a c 0=0:=by
  simp [adaptiveTotalEnergy,adaptiveCompletedEnergy,adaptiveResetSquare,adaptivePending,adaptiveHeld]
end
end R324
