import R17.BirthFlow

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Actual forward population with births permitted through level
cut only. This is a positive subpopulation of the original birth flow. -/
def cappedArrival (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (cut:ℕ):ℕ→I→ℝ
  | 0 => fun q=>if lev q=0 then birthMass parent a q else 0
  | k+1 => fun q=>(∑p,cappedArrival parent a lev cut k p*retainedTransition parent a p q)+
      if lev q=k+1∧k+1≤cut then birthMass parent a q else 0

lemma cappedArrival_eq_before_cut (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (cut:ℕ):
    ∀k,k≤cut→∀q,cappedArrival parent a lev cut k q=arrival parent a lev k q:=by
  intro k
  induction k with
  | zero=>intro _ q;rfl
  | succ k ih=>
    intro hk q
    rw [cappedArrival,arrival]
    simp_rw [ih (by omega)]
    simp [hk]

lemma cappedArrival_nonneg (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (cut:ℕ) (ha:∀p,0≤a p)
    (hgrowth:∀p q,parent q=some p→ a p≤childTotal parent a p):
    ∀k q,0≤cappedArrival parent a lev cut k q:=by
  intro k
  induction k with
  | zero=>
    intro q
    unfold cappedArrival
    split_ifs
    · exact birthMass_nonneg parent ha hgrowth _
    · norm_num
  | succ k ih=>
    intro q
    rw [cappedArrival]
    apply add_nonneg (sum_nonneg fun p _=>mul_nonneg (ih p) (retainedTransition_nonneg parent ha _ _))
    split_ifs
    · exact birthMass_nonneg parent ha hgrowth _
    · norm_num

lemma cappedArrival_mono (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) {cut cut':ℕ} (hc:cut≤cut')
    (ha:∀p,0≤a p) (hgrowth:∀p q,parent q=some p→ a p≤childTotal parent a p):
    ∀k q,cappedArrival parent a lev cut k q≤cappedArrival parent a lev cut' k q:=by
  intro k
  induction k with
  | zero=>intro q;rfl
  | succ k ih=>
    intro q
    simp only [cappedArrival]
    apply add_le_add (sum_le_sum fun p _=>mul_le_mul_of_nonneg_right (ih p) (retainedTransition_nonneg parent ha _ _))
    by_cases h:lev q=k+1∧k+1≤cut
    · rw [if_pos h,if_pos ⟨h.1,h.2.trans hc⟩]
    · rw [if_neg h]
      split_ifs
      · exact birthMass_nonneg parent ha hgrowth _
      · norm_num

lemma cappedArrival_le_arrival (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (cut:ℕ) (ha:∀p,0≤a p)
    (hgrowth:∀p q,parent q=some p→ a p≤childTotal parent a p) (k:ℕ) (q:I):
    cappedArrival parent a lev cut k q≤arrival parent a lev k q := by
  rw [←cappedArrival_eq_before_cut parent a lev (max cut k) k (le_max_right _ _) q]
  exact cappedArrival_mono parent a lev (le_max_left _ _) ha hgrowth _ _

/-- Terminal measure indexed by exact birth time, constructed as
successive differences of the positive capped populations. -/
def terminalBirthMass (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ) (m:ℕ) (q:I):ℝ :=
  match m with
  | 0 => cappedArrival parent a lev 0 N q
  | j+1 => cappedArrival parent a lev (j+1) N q-cappedArrival parent a lev j N q

lemma terminalBirthMass_nonneg (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ)
    (ha:∀p,0≤a p) (hgrowth:∀p q,parent q=some p→ a p≤childTotal parent a p) (m:ℕ) (q:I):
    0≤terminalBirthMass parent a lev N m q:=by
  cases m with
  | zero=>exact cappedArrival_nonneg parent a lev 0 ha hgrowth _ _
  | succ j=>exact sub_nonneg.mpr (cappedArrival_mono parent a lev (Nat.le_succ j) ha hgrowth _ _)

lemma terminalBirthMass_partial (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ):
    ∀cut q,(∑m∈range (cut+1),terminalBirthMass parent a lev N m q)=cappedArrival parent a lev cut N q:=by
  intro cut
  induction cut with
  | zero=>intro q;simp [terminalBirthMass]
  | succ j ih=>
    intro q
    rw [sum_range_succ,ih,terminalBirthMass]
    ring

/-- Parent pullback to an earlier stage; outside an existing ancestor
it returns zero. On the unrolled actual prefix tree this is precisely
evaluation at the prefix indexed by the earlier level. -/
def ancestralPullback (parent:I→Option I) (f:I→ℝ):ℕ→I→ℝ
  | 0 => f
  | k+1 => fun q=>match parent q with
    | none => 0
    | some p => ancestralPullback parent f k p

lemma ancestralPullback_parent (parent:I→Option I) (f:I→ℝ) (l:ℕ) {p q:I}
    (h:parent q=some p):
    ancestralPullback parent f (l+1) q=ancestralPullback parent f l p:=by simp [ancestralPullback,h]

/-- Conservation of a capped subpopulation paired with an actual
ancestor test along a later edge. Positive parent nodes must have
positive total child mass. This is the true finite-tree formulation. -/
theorem capped_ancestor_step (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N cut j l:ℕ)
    (hcut:cut≤j) (hj:j<N)
    (hlev:∀p q,parent q=some p→lev q=lev p+1) (hN:∀p,lev p≤N)
    (ha:∀p,0≤a p) (hgrowth:∀p,lev p<N→ a p≤childTotal parent a p)
    (f:I→ℝ):
    (∑q,cappedArrival parent a lev cut (j+1) q*ancestralPullback parent f (l+1) q)=
      ∑p,cappedArrival parent a lev cut j p*ancestralPullback parent f l p := by
  have hg:∀p q,parent q=some p→ a p≤childTotal parent a p:=by
    intro p q hp
    exact hgrowth p (by have H:=hlev p q hp;have HN:=hN q;omega)
  let u:=fun p=>cappedArrival parent a lev cut j p
  have hu:∀p,0≤u p:=cappedArrival_nonneg parent a lev cut ha hg j
  have hule:∀p,u p≤a p:=by
    intro p
    refine (cappedArrival_le_arrival parent a lev cut ha hg j p).trans ?_
    rw [arrival_occupation parent a lev hlev]
    split_ifs
    · exact le_rfl
    · exact ha p
  have huLevel:∀p,u p≠0→lev p=j:=by
    intro p hp
    by_contra hne
    have H:=cappedArrival_le_arrival parent a lev cut ha hg j p
    rw [arrival_occupation parent a lev hlev,if_neg hne] at H
    exact hp (le_antisymm H (hu p))
  have huRow:∀p,u p≠0→(∑q,retainedTransition parent a p q)=1:=by
    intro p hp
    have hpos:childTotal parent a p≠0:=by
      intro hz
      have hJ:=huLevel p hp
      have H:=hgrowth p (by omega)
      rw [hz] at H
      exact hp (le_antisymm ((hule p).trans H) (hu p))
    rw [retainedTransition_mass,if_neg hpos]
  have hcap:∀q,cappedArrival parent a lev cut (j+1) q=
      ∑p,u p*retainedTransition parent a p q:=by
    intro q
    change (∑ p, u p * retainedTransition parent a p q) + (if lev q = j+1 ∧ j+1≤cut then birthMass parent a q else 0) = _
    rw [if_neg (by omega : ¬(lev q=j+1∧j+1≤cut)),add_zero]
  simp_rw [hcap,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have H:∀q,u p*retainedTransition parent a p q*ancestralPullback parent f (l+1) q=
        (u p*ancestralPullback parent f l p)*retainedTransition parent a p q:=by
    intro q
    by_cases he:parent q=some p
    · rw [ancestralPullback_parent parent f l he]
      ring
    · simp [retainedTransition,he]
  simp_rw [H,←mul_sum]
  by_cases hz:u p=0
  · change _ = u p * ancestralPullback parent f l p
    rw [hz,zero_mul,zero_mul]
  · rw [huRow p hz,mul_one]

/-- Full terminal birth occupation for every time k. The subpopulation
born by k is transported to the terminal level with the genuine
ancestor test; it realizes exactly the scalar mass prescribed at level k. -/
theorem terminalBirth_occupation (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N k:ℕ)
    (hk:k≤N) (hlev:∀p q,parent q=some p→lev q=lev p+1)
    (hN:∀p,lev p≤N) (ha:∀p,0≤a p)
    (hgrowth:∀p,lev p<N→ a p≤childTotal parent a p) (f:I→ℝ):
    (∑q,(∑m∈range (k+1),terminalBirthMass parent a lev N m q)*ancestralPullback parent f (N-k) q)=
      ∑q∈univ.filter (fun q=>lev q=k),a q*f q := by
  simp_rw [terminalBirthMass_partial]
  have H:∀l,k+l≤N→
      (∑q,cappedArrival parent a lev k (k+l) q*ancestralPullback parent f l q)=
      ∑q∈univ.filter (fun q=>lev q=k),a q*f q:=by
    intro l
    induction l with
    | zero=>
      intro _
      simp only [add_zero,ancestralPullback]
      simp_rw [cappedArrival_eq_before_cut parent a lev k k le_rfl,arrival_occupation parent a lev hlev]
      rw [sum_filter]
      apply sum_congr rfl
      intro q _
      split_ifs <;> simp
    | succ l ih=>
      intro h
      rw [show k+(l+1)=k+l+1 by omega,capped_ancestor_step parent a lev N k (k+l) l
        (by omega) (by omega) hlev hN ha hgrowth f]
      exact ih (by omega)
  have H' := H (N-k) (by omega)
  rwa [show k+(N-k)=N by omega] at H'

end
end R17
