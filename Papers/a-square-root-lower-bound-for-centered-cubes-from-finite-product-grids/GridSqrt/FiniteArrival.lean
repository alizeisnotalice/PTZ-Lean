import GridSqrt.FiniteCycle
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-! A finite exact-probability receiver for stochastic ordering.
Instead of importing a quantile-coupling assumption, replace one independent
arrival coordinate at a time and use upper-tail monotonicity.
Draft proof source; actual geometric pushforward is a separate interface. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open Finset
open scoped BigOperators

structure FinLaw (α : Type*) [Fintype α] where
  mass : α→ℝ
  nonneg : ∀ a,0≤mass a
  total : ∑ a,mass a=1

namespace FinLaw
variable {α β : Type*} [Fintype α] [Fintype β] (P : FinLaw α)

def avg (X : α→ℝ) : ℝ := ∑ a,P.mass a*X a

theorem avg_const (c : ℝ) : P.avg (fun _=>c)=c := by
  rw [avg,←Finset.sum_mul,P.total,one_mul]

theorem avg_mono {X Y : α→ℝ} (h : ∀ a,X a≤Y a) :
    P.avg X≤P.avg Y :=
  Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (h a) (P.nonneg a)

theorem avg_comm (Q : FinLaw β) (F : α→β→ℝ) :
    P.avg (fun a=>Q.avg (F a))=Q.avg (fun b=>P.avg (fun a=>F a b)) := by
  unfold avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

def prob (E : α→Prop) : ℝ := by
  classical
  exact P.avg (fun a=>if E a then 1 else 0)

theorem prob_eq_sum (E : α→Prop) :
    P.prob E=(∑ a∈Finset.univ.filter E,P.mass a) := by
  classical
  unfold prob avg
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : E a <;> simp [h]

theorem prob_congr {E E' : α→Prop} (h : ∀ a,E a↔E' a) :
    P.prob E=P.prob E' := by
  have he : E=E' := funext fun a=>propext (h a)
  rw [he]

theorem prob_nonneg (E : α→Prop) : 0≤P.prob E := by
  classical
  rw [prob_eq_sum]
  exact Finset.sum_nonneg fun a _=>P.nonneg a

theorem prob_false : P.prob (fun _=>False)=0 := by
  classical
  rw [prob_eq_sum]
  simp

theorem prob_complement (E : α→Prop) :
    P.prob (fun x=>¬E x)=1-P.prob E := by
  classical
  apply eq_sub_of_add_eq'
  unfold prob avg
  rw [←Finset.sum_add_distrib]
  refine Eq.trans ?_ P.total
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : E a <;> simp [ha]

def prod (Q : FinLaw β) : FinLaw (α×β) where
  mass z := P.mass z.1*Q.mass z.2
  nonneg z := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by
    simp only [Fintype.sum_prod_type,←Finset.mul_sum,Q.total,mul_one,P.total]

theorem avg_prod (Q : FinLaw β) (F : α×β→ℝ) :
    (P.prod Q).avg F = P.avg (fun a=>Q.avg (fun b=>F (a,b))) := by
  simp only [avg,prod,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum]

def tensor (n : ℕ) : FinLaw (Fin n→α) where
  mass x := ∏ i,P.mass (x i)
  nonneg x := Finset.prod_nonneg fun _ _=>P.nonneg _
  total := by
    rw [←Fintype.prod_sum (fun (_:Fin n) a=>P.mass a)]
    simp [P.total]

theorem tensor_zero (X : (Fin 0→α)→ℝ) :
    (P.tensor 0).avg X=X Fin.elim0 := by
  have he : X=fun _=>X Fin.elim0 :=
    funext fun w=>congrArg X (Subsingleton.elim _ _)
  exact (congrArg (P.tensor 0).avg he).trans ((P.tensor 0).avg_const _)

theorem tensor_cons {n : ℕ} (X : (Fin (n+1)→α)→ℝ) :
    (P.tensor (n+1)).avg X=P.avg (fun a=>(P.tensor n).avg (fun w=>X (Fin.cons a w))) := by
  let e : α × (Fin n→α) ≃ (Fin (n+1)→α) := Fin.consEquiv (fun _=>α)
  refine Eq.trans ?_ (P.avg_prod (P.tensor n) (fun z=>X (e z)))
  unfold avg
  symm
  apply Fintype.sum_equiv e
  intro z
  simp only [prod,tensor,e,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem tensor_prob_cons {n : ℕ} (E : (Fin (n+1)→α)→Prop) :
    (P.tensor (n+1)).prob E=P.avg (fun a=>(P.tensor n).prob (fun w=>E (Fin.cons a w))) := by
  classical
  unfold prob
  rw [tensor_cons]

end FinLaw

/-- CDF below a rank k; H means final (non-arrival before H). -/
def arrivalCDF {H : ℕ} (P : FinLaw (Fin (H+1))) (k : ℕ) : ℝ :=
  P.prob (fun a=>a.val<k)

def upperArrival {H : ℕ} (E : Fin (H+1)→Prop) : Prop :=
  ∀ t u,t≤u→E t→E u

theorem upper_event_domination {H : ℕ} (P Q : FinLaw (Fin (H+1)))
    (hc : ∀ k,arrivalCDF P k≤arrivalCDF Q k)
    (E : Fin (H+1)→Prop) (hE : upperArrival E) :
    Q.prob E≤P.prob E := by
  classical
  let S := Finset.univ.filter E
  by_cases hs : S.Nonempty
  · let t := S.min' hs
    have ht : E t := (mem_filter.mp (S.min'_mem hs)).2
    have he (u : Fin (H+1)) : E u↔t≤u := by
      constructor
      · intro hu
        exact S.min'_le u (mem_filter.mpr ⟨mem_univ _,hu⟩)
      · exact fun h=>hE t u h ht
    have he' (u : Fin (H+1)) : E u↔¬u.val<t.val := by
      rw [he,not_lt]
      rfl
    rw [Q.prob_congr he',P.prob_congr he',Q.prob_complement,P.prob_complement]
    exact sub_le_sub_left (hc t.val) 1
  · have he (u : Fin (H+1)) : E u↔False := by
      constructor
      · intro hu
        exact hs ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
      · exact False.elim
    rw [Q.prob_congr he,P.prob_congr he,Q.prob_false,P.prob_false]

/-- Independent product arrival domination, proved using finite weighted
sums; genuine law on all vectors of possible arrival times. -/
theorem product_arrival_domination {H : ℕ} (P Q : FinLaw (Fin (H+1)))
    (hc : ∀ k,arrivalCDF P k≤arrivalCDF Q k) (N : ℕ)
    (E : (Fin N→Fin (H+1))→Prop)
    (hE : ∀ v w,(∀ i,v i≤w i)→E v→E w) :
    (Q.tensor N).prob E≤(P.tensor N).prob E := by
  classical
  induction N with
  | zero =>
    unfold FinLaw.prob
    rw [FinLaw.tensor_zero,FinLaw.tensor_zero]
  | succ N ih =>
    let E' (a : Fin (H+1)) (w : Fin N→Fin (H+1)) := E (Fin.cons a w)
    have hUpperW (a : Fin (H+1)) :
        ∀ v w,(∀ i,v i≤w i)→E' a v→E' a w := by
      intro v w h he
      apply hE (Fin.cons a v) (Fin.cons a w) ?_ he
      intro i
      cases i using Fin.cases
      · simp
      · simpa using h _
    have hUpperA (w : Fin N→Fin (H+1)) :
        upperArrival (fun a=>E' a w) := by
      intro a b hab ha
      apply hE (Fin.cons a w) (Fin.cons b w) ?_ ha
      intro i
      cases i using Fin.cases
      · simpa using hab
      · simp
    rw [FinLaw.tensor_prob_cons,FinLaw.tensor_prob_cons]
    change Q.avg (fun a=>(Q.tensor N).prob (E' a)) ≤
      P.avg (fun a=>(P.tensor N).prob (E' a))
    calc
      _ = (Q.tensor N).avg (fun w=>Q.prob (fun a=>E' a w)) := by
        unfold FinLaw.prob
        exact Q.avg_comm (Q.tensor N) _
      _ ≤ (Q.tensor N).avg (fun w=>P.prob (fun a=>E' a w)) :=
        (Q.tensor N).avg_mono (fun w=>upper_event_domination P Q hc _ (hUpperA w))
      _ = P.avg (fun a=>(Q.tensor N).prob (E' a)) := by
        unfold FinLaw.prob
        exact ((P.avg_comm (Q.tensor N) _)).symm
      _ ≤ _ := P.avg_mono (fun a=>ih (E' a) (hUpperW a))

/-- Finite event of no return through H; its monotonicity is in the
genuine arrival rank of each coordinate. -/
def prefixCount {N H : ℕ} (w : Fin N→Fin (H+1)) (h : ℕ) : ℕ :=
  (Finset.univ.filter (fun i=> (w i).val<h)).card

def strictBallot {N H : ℕ} (w : Fin N→Fin (H+1)) : Prop :=
  ∀ h : ℕ, 1≤h → h≤H → prefixCount w h<h

theorem strictBallot_upper {N H : ℕ} (v w : Fin N→Fin (H+1))
    (hvw : ∀ i,v i≤w i) (hv : strictBallot v) :
    strictBallot w := by
  intro h hh hH
  have hh' : prefixCount w h≤prefixCount v h := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact lt_of_le_of_lt (hvw i) hi
  exact hh'.trans_lt (hv h hh hH)

theorem strictBallot_domination {H : ℕ} (P Q : FinLaw (Fin (H+1)))
    (hc : ∀ k,arrivalCDF P k≤arrivalCDF Q k) (N : ℕ) :
    (Q.tensor N).prob strictBallot≤(P.tensor N).prob strictBallot :=
  product_arrival_domination P Q hc N strictBallot strictBallot_upper

end GridSqrt
