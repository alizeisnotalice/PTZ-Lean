import R17.StoppedForest

namespace R17
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I:Type*} [Fintype I] [DecidableEq I]

def childTotal (parent:I→Option I) (a:I→ℝ) (p:I):ℝ:=
    ∑ q,stoppedEdgeWeight parent p q*a q

def retainedTransition (parent:I→Option I) (a:I→ℝ) (p q:I):ℝ:=
  if parent q=some p then a q/(childTotal parent a p) else 0

def birthMass (parent:I→Option I) (a:I→ℝ) (q:I):ℝ:=
  a q-∑ p,a p*retainedTransition parent a p q

lemma childTotal_nonneg (parent:I→Option I) {a:I→ℝ}
    (ha:∀i,0≤a i) (p:I):
    0≤childTotal parent a p :=
  sum_nonneg fun q _=>mul_nonneg (by unfold stoppedEdgeWeight;split_ifs <;> norm_num) (ha q)

lemma retainedTransition_nonneg (parent:I→Option I) {a:I→ℝ}
    (ha:∀i,0≤a i) (p q:I) :
    0≤retainedTransition parent a p q := by
  unfold retainedTransition
  split_ifs
  · exact div_nonneg (ha q) (childTotal_nonneg parent ha p)
  · exact le_rfl

lemma retainedTransition_formula (parent:I→Option I) (a:I→ℝ) (p q:I) :
    retainedTransition parent a p q=stoppedEdgeWeight parent p q*a q/(childTotal parent a p) := by
  unfold retainedTransition stoppedEdgeWeight
  split_ifs <;> simp

/-- A true finite proportionally-distributed row either sums to one, or
has zero child mass and thus zero row. A positive parent can never be a
zero row under the genuine scalar mass-growth hypothesis. -/
theorem retainedTransition_mass (parent:I→Option I) (a:I→ℝ) (p:I):
    ∑q,retainedTransition parent a p q =
      if childTotal parent a p=0 then 0 else 1 := by
  simp_rw [retainedTransition_formula]
  rw [←sum_div,←childTotal]
  split_ifs with h
  · simp [h]
  · exact div_self h

lemma incoming_retained_unique (parent:I→Option I) (a u:I→ℝ) (q:I):
    (∑p,u p*retainedTransition parent a p q)=
      match parent q with
      | none=>0
      | some p=>u p*(a q/childTotal parent a p) := by
  cases h:parent q with
  | none => simp [retainedTransition,h]
  | some p =>
    simp_rw [retainedTransition,h,Option.some.injEq,mul_ite,mul_zero]
    rw [sum_ite_eq]
    simp

/-- Birth mass is the actual missing scalar mass after retaining every
pre-existing parent's mass and distributing it in proportion to child
masses. The proof covers a zero total without division assumptions. -/
theorem birthMass_nonneg (parent:I→Option I) {a:I→ℝ}
    (ha:∀i,0≤a i)
    (hgrowth:∀p q,parent q=some p→a p≤childTotal parent a p)
    (q:I):0≤birthMass parent a q:=by
  unfold birthMass
  rw [incoming_retained_unique]
  cases h:parent q
  · simp [ha q]
  · rename_i p
    have hs:=childTotal_nonneg parent ha p
    by_cases hz:childTotal parent a p=0
    · simp [hz,ha q]
    · have hpos:0<childTotal parent a p:=lt_of_le_of_ne hs (Ne.symm hz)
      apply sub_nonneg.mpr
      exact (mul_le_mul_of_nonneg_right (hgrowth p q h) (div_nonneg (ha q) hs)).trans_eq
        (by field_simp [hz])

lemma birthMass_balance (parent:I→Option I) (a:I→ℝ) (q:I):
    (∑p,a p*retainedTransition parent a p q)+birthMass parent a q=a q:=by
  unfold birthMass
  ring

/-- Total mass of a genuine distributed submeasure is unchanged when its
support consists of parents whose pre-existing mass is bounded by their
total child mass. This is the no-loss part of the forward path receiver. -/
theorem retained_mass_preservation (parent:I→Option I) {a u:I→ℝ}
    (ha:∀i,0≤a i) (hu:∀i,0≤u i) (hle:∀p,u p≤a p)
    (hgrowth:∀p,u p≠0 → a p≤childTotal parent a p):
    (∑q,∑p,u p*retainedTransition parent a p q)=∑p,u p := by
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [←mul_sum,retainedTransition_mass]
  by_cases h:u p=0
  · simp [h]
  · have hchild:childTotal parent a p≠0:=by
      intro hn
      exact h (le_antisymm ((hle p).trans ((hgrowth p h).trans_eq hn)) (hu p))
    rw [if_neg hchild,mul_one]

/-- Actual time-indexed population of unrolled forest nodes under
proportional continuation and births. -/
def arrival (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ):ℕ→I→ℝ
  | 0=>fun q=>if lev q=0 then birthMass parent a q else 0
  | k+1=>fun q=>(∑p,arrival parent a lev k p*retainedTransition parent a p q)+
      if lev q=k+1 then birthMass parent a q else 0

/-- The exact occupation identity at every level. This is a finite
actual measure-flow construction; the only forest hypothesis is that
each declared parent edge raises level by one. -/
theorem arrival_occupation (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ)
    (hlev:∀p q,parent q=some p→lev q=lev p+1):
    ∀ k q,arrival parent a lev k q=if lev q=k then a q else 0 := by
  intro k
  induction k with
  | zero =>
    intro q
    by_cases h:lev q=0
    · have hp:parent q=none := by
        cases hh:parent q
        · rfl
        · exfalso;have H:=hlev _ q hh;omega
      simp [arrival,h,birthMass,incoming_retained_unique,hp]
    · simp [arrival,h]
  | succ k ih =>
    intro q
    simp only [arrival,ih]
    have hsum : (∑p,(if lev p=k then a p else 0)*retainedTransition parent a p q)=
        if lev q=k+1 then ∑p,a p*retainedTransition parent a p q else 0 := by
      by_cases hq:lev q=k+1
      · rw [if_pos hq]
        apply sum_congr rfl
        intro p hp
        by_cases h:parent q=some p
        · have he:lev p=k:=by have H:=hlev p q h;omega
          rw [if_pos he]
        · simp [retainedTransition,h]
      · rw [if_neg hq]
        apply sum_eq_zero
        intro p hp
        by_cases h:parent q=some p
        · have he:lev p≠k:=by intro H;apply hq;rw [hlev p q h,H]
          rw [if_neg he,zero_mul]
        · simp [retainedTransition,h]
    rw [hsum]
    split_ifs
    · exact birthMass_balance parent a q
    · norm_num

end
end R17
