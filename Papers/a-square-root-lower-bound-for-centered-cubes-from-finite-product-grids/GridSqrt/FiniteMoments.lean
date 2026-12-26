import GridSqrt.FiniteArrival
import GridSqrt.Scalar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact finite-product exponential moment and Chernoff receiver
for the long-range return bound. Draft, no compiler result claimed. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open Real Finset
open scoped BigOperators

namespace FinLaw
variable {α : Type*} [Fintype α] (P : FinLaw α)

theorem avg_const_mul (c : ℝ) (X : α→ℝ) :
    P.avg (fun a=>c*X a)=c*P.avg X := by
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem avg_add (X Y : α→ℝ) :
    P.avg (fun a=>X a+Y a)=P.avg X+P.avg Y := by
  simp [avg,mul_add,Finset.sum_add_distrib]

theorem avg_product {n : ℕ} (X : Fin n→α→ℝ) :
    (P.tensor n).avg (fun w=>∏ i,X i (w i))=∏ i,P.avg (X i) := by
  unfold avg tensor
  simp only [←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a=>P.mass a*X i a)).symm

theorem avg_sub (X Y : α→ℝ) :
    P.avg (fun a=>X a-Y a)=P.avg X-P.avg Y := by
  simp [avg,mul_sub,Finset.sum_sub_distrib]

theorem avg_sum {β : Type*} [Fintype β] (X : β→α→ℝ) :
    P.avg (fun a=>∑ i,X i a)=∑ i,P.avg (X i) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_single_coord {N : ℕ} (X : α→ℝ) (j : Fin N) :
    (P.tensor N).avg (fun w=>X (w j))=P.avg X := by
  classical
  let G (i : Fin N) (a : α) := if i=j then X a else 1
  have he (w : Fin N→α) : (∏ i,G i (w i))=X (w j) := by
    unfold G
    simp
  have hP : ∀ i,P.avg (G i)=if i=j then P.avg X else 1 := by
    intro i
    by_cases hi : i=j
    · simp [G,hi]
    · simp [G,hi,avg_const]
  have hh := P.avg_product (n:=N) G
  simp_rw [he,hP] at hh
  simpa using hh

theorem prob_le_one (E : α→Prop) : P.prob E≤1 := by
  calc
    _ ≤ P.avg (fun _=>1) := by
      unfold prob
      apply P.avg_mono
      intro x
      split <;> norm_num
    _ = 1 := P.avg_const 1
end FinLaw

/-- Count of successes of a genuine coordinate predicate in a finite
independent tensor law. -/
def eventCount {α : Type*} [Fintype α] {N : ℕ} (E : α→Prop)
    (w : Fin N→α) : ℕ :=
  (Finset.univ.filter (fun i=>E (w i))).card

theorem eventCount_eq_sum {α : Type*} [Fintype α] {N : ℕ} (E : α→Prop)
    (w : Fin N→α) : (eventCount E w:ℝ)=
      ∑ i, if E (w i) then (1:ℝ) else 0 := by
  unfold eventCount
  rw [←Finset.sum_filter,Finset.sum_const]
  simp

theorem eventCount_exp_avg {α : Type*} [Fintype α] (P : FinLaw α)
    (E : α→Prop) (N : ℕ) (t : ℝ) :
    (P.tensor N).avg (fun w=>Real.exp (t*(eventCount E w:ℝ))) =
      (1+P.prob E*(Real.exp t-1))^N := by
  have hfactor (w : Fin N→α) :
      Real.exp (t*(eventCount E w:ℝ))=
        ∏ i, if E (w i) then Real.exp t else 1 := by
    rw [eventCount_eq_sum,Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp
  rw [show (fun w : Fin N→α=>Real.exp (t*(eventCount E w:ℝ)))=
      (fun w=>∏ i,if E (w i) then Real.exp t else 1) from funext hfactor]
  rw [FinLaw.avg_product (X:=fun _ a=>if E a then Real.exp t else 1)]
  have he : (fun x : α=>if E x then Real.exp t else 1)=
      (fun x=>1+(Real.exp t-1)*(if E x then 1 else 0)) := by
    funext x
    split <;> ring
  simp_rw [he,FinLaw.avg_add,FinLaw.avg_const,FinLaw.avg_const_mul]
  simp only [FinLaw.prob,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

/-- Exponential Markov and actual tensor MGF, no binomial-tail
bound is assumed. -/
theorem finite_chernoff {α : Type*} [Fintype α] (P : FinLaw α)
    (E : α→Prop) (N h : ℕ) {t : ℝ} (ht : 0<t) :
    (P.tensor N).prob (fun w=>h≤eventCount E w) ≤
      Real.exp (-t*(h:ℝ)+(N:ℝ)*P.prob E*(Real.exp t-1)) := by
  let Q := P.tensor N
  let f := fun w : Fin N→α => Real.exp (t*(eventCount E w:ℝ))
  have hmark : Q.prob (fun w=>h≤eventCount E w) ≤
      Real.exp (-t*(h:ℝ))*Q.avg f := by
    unfold FinLaw.prob
    rw [←FinLaw.avg_const_mul]
    apply Q.avg_mono
    intro w
    split
    next hw =>
      dsimp [f]
      rw [←Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have hcast : (h:ℝ)≤eventCount E w := by exact_mod_cast hw
      linarith [mul_le_mul_of_nonneg_left hcast ht.le]
    next _ => exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hr : 0≤P.prob E := P.prob_nonneg E
  have hs : 0≤Real.exp t-1 := by rw [sub_nonneg,Real.one_le_exp_iff];exact ht.le
  have h1 : 0≤1+P.prob E*(Real.exp t-1) := by positivity
  have h2 := Real.add_one_le_exp (P.prob E*(Real.exp t-1))
  have h3 : (1+P.prob E*(Real.exp t-1))^N ≤
      Real.exp ((N:ℝ)*P.prob E*(Real.exp t-1)) := by
    rw [mul_assoc,Real.exp_nat_mul]
    exact pow_le_pow_left₀ h1 (by linarith) N
  refine hmark.trans ?_
  dsimp [Q,f]
  rw [eventCount_exp_avg,Real.exp_add]
  exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

theorem chernoff_rate_pos {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) :
    0<Real.log (1/ρ)-1+ρ := by
  rw [one_div,Real.log_inv]
  have h := Real.log_lt_sub_one_of_pos (x:=ρ) hρ hρ1.ne
  linarith

/-- Literal scalar exponential tail e^{-h(log(1/ρ)-1+ρ)}. -/
theorem finite_chernoff_rho {α : Type*} [Fintype α] (P : FinLaw α)
    (E : α→Prop) (N h : ℕ) {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1)
    (hmean : (N:ℝ)*P.prob E≤ρ*(h:ℝ)) :
    (P.tensor N).prob (fun w=>h≤eventCount E w) ≤
      Real.exp (-(h:ℝ)*(Real.log (1/ρ)-1+ρ)) := by
  have ht : 0<Real.log (1/ρ) := Real.log_pos ((one_lt_div hρ).2 (by simpa using hρ1))
  refine (finite_chernoff P E N h ht).trans (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_log (by positivity : 0<1/ρ)]
  have hh : 0≤1/ρ-1 := by
    exact sub_nonneg.mpr ((le_div_iff₀ hρ).mpr (by linarith))
  have hmul := mul_le_mul_of_nonneg_right hmean hh
  have he : ρ*(h:ℝ)*(1/ρ-1)=(h:ℝ)*(1-ρ) := by field_simp [hρ.ne']
  rw [he] at hmul
  linarith

end GridSqrt
