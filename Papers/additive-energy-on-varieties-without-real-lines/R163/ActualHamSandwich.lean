import R163.ActualWallDimension
import Mathlib.Topology.Algebra.MvPolynomial

/-! Discrete polynomial ham sandwich from precisely one standard odd-map
zero statement (Borsuk–Ulam). No partition cell balance is assumed here.
The polynomial basis and finite-family sign cardinality transfer are
genuine and exact. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Standard continuous odd map theorem, formulated on arbitrary finite
real-coordinate spaces. This remains an explicit premise, not an axiom. -/
def FiniteOddZero : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β],
    Fintype.card β<Fintype.card α →
    ∀ F : (α→ℝ)→(β→ℝ),Continuous F → (∀ x,F (-x)= -(F x)) →
      ∃ x≠0,F x=0

def FinitePolynomialBisect : Prop :=
  ∀ k K m : ℕ, m<(K+1)^k →
    ∀ A : Fin m→Finset (RealCoords k),
      ∃ q : MvPolynomial (Fin k) ℝ,q≠0 ∧ q.totalDegree≤k*K ∧
        ∀ i, 2*((A i).filter (fun x=>0<MvPolynomial.eval x q)).card≤(A i).card ∧
          2*((A i).filter (fun x=>MvPolynomial.eval x q<0)).card≤(A i).card

abbrev RealPoly (k : ℕ) := MvPolynomial (Fin k) ℝ
abbrev CubeIndex (k K : ℕ) := Fin k→Fin (K+1)

def cubeExponent {k K : ℕ} (i : CubeIndex k K) : Fin k→₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j=>(i j).val)

theorem cubeExponent_injective (k K : ℕ) : Function.Injective (cubeExponent (k:=k) (K:=K)) := by
  intro i j h
  funext z
  apply Fin.ext
  have H := congrArg (fun m : Fin k→₀ ℕ=>m z) h
  simpa [cubeExponent,Finsupp.coe_equivFunOnFinite_symm] using H

def cubePolynomial {k K : ℕ} (c : CubeIndex k K→ℝ) : RealPoly k :=
  ∑ i,MvPolynomial.monomial (cubeExponent i) (c i)

theorem cubePolynomial_coeff {k K : ℕ} (c : CubeIndex k K→ℝ) (i : CubeIndex k K) :
    (cubePolynomial c).coeff (cubeExponent i)=c i := by
  classical
  unfold cubePolynomial
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    rw [MvPolynomial.coeff_monomial]
    have hn : cubeExponent j≠cubeExponent i := fun h=>hne (cubeExponent_injective k K h)
    simp [hn,Ne.symm hn]
  · simp

theorem cubePolynomial_ne_zero {k K : ℕ} {c : CubeIndex k K→ℝ} (hc : c≠0) :
    cubePolynomial c≠0 := by
  intro h
  apply hc
  funext i
  have H := cubePolynomial_coeff c i
  rw [h,MvPolynomial.coeff_zero] at H
  exact H.symm

theorem cubePolynomial_degree {k K : ℕ} (c : CubeIndex k K→ℝ) :
    (cubePolynomial c).totalDegree≤k*K := by
  classical
  apply totalDegree_finsetSum_le
  intro i hi
  apply (totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
  calc
    _ ≤ ∑ _j : Fin k,K := Finset.sum_le_sum (fun j hj=>by
      change cubeExponent i j≤K
      simpa [cubeExponent,Finsupp.coe_equivFunOnFinite_symm] using Nat.le_of_lt_succ (i j).isLt)
    _ = _ := by simp

theorem cubePolynomial_neg {k K : ℕ} (c : CubeIndex k K→ℝ) :
    cubePolynomial (-c)= -(cubePolynomial c) := by
  simp [cubePolynomial,Pi.neg_apply,Finset.sum_neg_distrib]

theorem cubePolynomial_eval_continuous {k K : ℕ} (x : RealCoords k) :
    Continuous (fun c : CubeIndex k K→ℝ=>MvPolynomial.eval x (cubePolynomial c)) := by
  classical
  simp only [cubePolynomial,map_sum,MvPolynomial.eval_monomial]
  apply continuous_finset_sum
  intro i hi
  exact (continuous_apply i).mul continuous_const

/-- A continuous nonnegative score is positive precisely if more than half
the actual finite points are strictly above zero. The sum of products over
the strict-majority subsets avoids discontinuous sorting/medians. -/
def majorityScore {α : Type*} [DecidableEq α] (A : Finset α) (f : α→ℝ) : ℝ :=
  ∑ S ∈ A.powersetCard (A.card/2+1), ∏ x∈S, max (f x) 0

theorem majorityScore_nonneg {α : Type*} [DecidableEq α] (A : Finset α) (f : α→ℝ) :
    0 ≤ majorityScore A f := by
  apply Finset.sum_nonneg
  intro S hS
  exact Finset.prod_nonneg (fun x hx=>le_max_right _ _)

theorem majorityScore_pos_iff {α : Type*} [DecidableEq α] (A : Finset α)
    (f : α→ℝ) : 0 < majorityScore A f ↔ A.card<2*(A.filter (fun x=>0<f x)).card := by
  classical
  let P := A.filter (fun x=>0<f x)
  unfold majorityScore
  constructor
  · intro h
    by_contra H
    push_neg at H
    have hzero (S : Finset α) (hS : S∈A.powersetCard (A.card/2+1)) :
        ∏ x∈S,max (f x) 0=0 := by
      obtain ⟨hSA,hSC⟩ := Finset.mem_powersetCard.mp hS
      have hnsub : ¬S⊆P := fun hs=>by
        have Hc:=Finset.card_le_card hs
        change 2*P.card≤A.card at H
        omega
      obtain ⟨x,hx,hnx⟩ := Finset.not_subset.mp hnsub
      have hfx : f x≤0 := by
        by_contra hh
        exact hnx (Finset.mem_filter.mpr ⟨hSA hx,lt_of_not_ge hh⟩)
      exact Finset.prod_eq_zero hx (max_eq_right hfx)
    rw [Finset.sum_eq_zero hzero] at h
    exact (lt_irrefl 0 h)
  · intro h
    change A.card<2*P.card at h
    have hsize : A.card/2+1≤P.card := by omega
    obtain ⟨S,hSP,hSC⟩ := Finset.exists_subset_card_eq hsize
    have hS : S∈A.powersetCard (A.card/2+1) := Finset.mem_powersetCard.mpr ⟨hSP.trans (Finset.filter_subset _ _),hSC⟩
    apply Finset.sum_pos'
    · intro T hT; exact Finset.prod_nonneg (fun _ _=>le_max_right _ _)
    · refine ⟨S,hS,Finset.prod_pos ?_⟩
      intro x hx
      exact ((Finset.mem_filter.mp (hSP hx)).2).trans_le (le_max_left _ _)

theorem majorityScore_continuous {α X : Type*} [DecidableEq α] [TopologicalSpace X]
    (A : Finset α) (f : X→α→ℝ) (hf : ∀ x,Continuous (fun t=>f t x)) :
    Continuous (fun t=>majorityScore A (f t)) := by
  unfold majorityScore
  apply continuous_finset_sum
  intro S hS
  apply continuous_finset_prod
  intro x hx
  exact (hf x).max continuous_const

theorem majorityScore_zero_pair {α : Type*} [DecidableEq α] (A : Finset α) (f : α→ℝ)
    (h : majorityScore A f=majorityScore A (fun x=> -f x)) :
    2*(A.filter (fun x=>0<f x)).card≤A.card ∧ 2*(A.filter (fun x=>f x<0)).card≤A.card := by
  classical
  let P := A.filter (fun x=>0<f x)
  let N := A.filter (fun x=>f x<0)
  have hd : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro x hp hn
    exact (not_lt_of_ge (Finset.mem_filter.mp hp).2.le) (Finset.mem_filter.mp hn).2
  have hU : P∪N⊆A := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint hd] at hcard
  change 2*P.card≤A.card ∧ 2*N.card≤A.card
  have hneg : (A.filter (fun x=>0< -f x))=N := by ext x; simp [N]
  constructor
  · by_contra hP
    have hp : 0 < majorityScore A f := (majorityScore_pos_iff A f).2 (lt_of_not_ge hP)
    have hn := (majorityScore_pos_iff A (fun x=> -f x)).1 (h ▸ hp)
    rw [hneg] at hn
    have hP' : A.card<2*P.card := lt_of_not_ge hP
    omega
  · by_contra hN
    have hp : 0 < majorityScore A (fun x=> -f x) := (majorityScore_pos_iff _ _).2 (by rw [hneg]; exact lt_of_not_ge hN)
    have hn := (majorityScore_pos_iff A f).1 (h.symm ▸ hp)
    change A.card<2*P.card at hn
    omega

/-- Exact polynomial ham sandwich from the finite-dimensional odd-map
theorem. The latter is the sole topological premise of this module. -/
theorem actual_polynomial_bisector_of_odd_zero (H : FiniteOddZero) : FinitePolynomialBisect := by
  classical
  intro k K m hm A
  let F := fun (c : CubeIndex k K→ℝ) (i : Fin m)=>
    majorityScore (A i) (fun x=>MvPolynomial.eval x (cubePolynomial c))-
      majorityScore (A i) (fun x=> -MvPolynomial.eval x (cubePolynomial c))
  have hcard : Fintype.card (Fin m)<Fintype.card (CubeIndex k K) := by simpa [Fintype.card_fun] using hm
  have hcont : Continuous F := by
    apply continuous_pi
    intro i
    exact (majorityScore_continuous _ _ cubePolynomial_eval_continuous).sub
      (majorityScore_continuous _ _ (fun x=>(cubePolynomial_eval_continuous x).neg))
  have hodd (c : CubeIndex k K→ℝ) : F (-c)= -(F c) := by
    funext i
    simp only [F,cubePolynomial_neg,map_neg,neg_neg,Pi.neg_apply]
    ring
  obtain ⟨c,hc,hF⟩ := H (CubeIndex k K) (Fin m) hcard F hcont hodd
  refine ⟨cubePolynomial c,cubePolynomial_ne_zero hc,cubePolynomial_degree c,fun i=>?_⟩
  have Hi := congrFun hF i
  change majorityScore (A i) (fun x=>MvPolynomial.eval x (cubePolynomial c))-
      majorityScore (A i) (fun x=> -MvPolynomial.eval x (cubePolynomial c))=0 at Hi
  exact majorityScore_zero_pair _ _ (sub_eq_zero.mp Hi)

end
end R163.Actual
