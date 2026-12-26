import R274.Main
import Mathlib.Algebra.MvPolynomial.Degrees

/-! True total-degree polynomial restriction versus Walsh degree on the
Boolean cube. This proves the equivalence stated in the introduction of
public v2 rather than interpreting the degree as a separate model. -/
namespace R274
open Finset MvPolynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def bitC {n:ℕ} (x:Fin n→Bool) (i:Fin n):ℂ:=if x i then 1 else 0

lemma complexDegree_mono {n d e:ℕ} (h:d≤e) {f:(Fin n→Bool)→ℂ} (hf:HasDegreeLe n d f):
    HasDegreeLe n e f:=by
  obtain ⟨c,hc,hf⟩:=hf
  exact ⟨c,fun S hs=>hc S (h.trans_lt hs),hf⟩

lemma complexDegree_add {n d:ℕ} {f g:(Fin n→Bool)→ℂ} (hf:HasDegreeLe n d f)
    (hg:HasDegreeLe n d g):HasDegreeLe n d (fun x=>f x+g x):=by
  obtain ⟨c,hc,hf⟩:=hf
  obtain ⟨e,he,hg⟩:=hg
  refine ⟨fun S=>c S+e S,fun S hs=>by simp [hc S hs,he S hs],?_⟩
  intro x
  simp [hf,hg,add_mul,Finset.sum_add_distrib]

lemma complexDegree_smul {n d:ℕ} (a:ℂ) {f:(Fin n→Bool)→ℂ} (hf:HasDegreeLe n d f):
    HasDegreeLe n d (fun x=>a*f x):=by
  obtain ⟨c,hc,hf⟩:=hf
  refine ⟨fun S=>a*c S,fun S hs=>by simp [hc S hs],?_⟩
  intro x
  dsimp only
  rw [hf,Finset.mul_sum]
  simp [mul_assoc]

lemma bitC_degree {n:ℕ} (i:Fin n):HasDegreeLe n 1 (fun x=>bitC x i):=by
  classical
  refine ⟨fun S=> (if S=∅ then 1/2 else 0)+(if S={i} then -1/2 else 0), ?_,?_⟩
  · intro S hs
    have h0:S≠∅:=by intro h;subst S;simp at hs
    have h1:S≠{i}:=by intro h;subst S;simp at hs
    simp [h0,h1]
  · intro x
    simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      walshCharC_empty,mul_one,walshCharC,walshChar,Finset.prod_singleton,bitC]
    cases x i <;> norm_num

lemma complexDegree_pow {n d:ℕ} {f:(Fin n→Bool)→ℂ} (hf:HasDegreeLe n d f) (k:ℕ):
    HasDegreeLe n (d*k) (fun x=>f x^k):=by
  induction k with
  | zero => simpa using (hasDegreeLe_const (n:=n) (d:=0) 1)
  | succ k ih => simpa [Nat.mul_succ,pow_succ] using hasDegreeLe_mul ih hf

lemma complexDegree_prod {n:ℕ} {I:Type*} (s:Finset I) (g:I→(Fin n→Bool)→ℂ) (e:I→ℕ)
    (hg:∀ i∈s,HasDegreeLe n (e i) (g i)):
    HasDegreeLe n (∑ i∈s,e i) (fun x=>∏ i∈s,g i x):=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasDegreeLe_const (n:=n) (d:=0) 1)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.prod_insert ha]
    exact hasDegreeLe_mul (hg a (mem_insert_self _ _)) (ih (fun i hi=>hg i (mem_insert_of_mem hi)))

lemma complexDegree_sum {n d:ℕ} {I:Type*} (s:Finset I) (g:I→(Fin n→Bool)→ℂ)
    (hg:∀ i∈s,HasDegreeLe n d (g i)):
    HasDegreeLe n d (fun x=>∑ i∈s,g i x):=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasDegreeLe_const (n:=n) (d:=d) 0)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact complexDegree_add (hg a (mem_insert_self _ _)) (ih (fun i hi=>hg i (mem_insert_of_mem hi)))

theorem polynomial_restriction_degree {n d:ℕ} (P:MvPolynomial (Fin n) ℂ) (hP:P.totalDegree≤d):
    HasDegreeLe n d (fun x=>MvPolynomial.eval (bitC x) P):=by
  classical
  conv => arg 3; ext x; rw [P.as_sum, map_sum]
  apply complexDegree_sum
  intro e he
  have hdeg:(e.sum fun _ a=>a)≤d:=(MvPolynomial.le_totalDegree he).trans hP
  simp_rw [MvPolynomial.eval_monomial,Finsupp.prod]
  apply complexDegree_mono hdeg
  apply complexDegree_smul
  exact complexDegree_prod e.support (fun i x=>bitC x i ^ e i) (fun i=>e i)
    (fun i _=>by simpa using complexDegree_pow (bitC_degree i) (e i))

def walshPolynomial {n:ℕ} (S:Finset (Fin n)):MvPolynomial (Fin n) ℂ:=
  ∏ i∈S, (1-MvPolynomial.C (2:ℂ)*MvPolynomial.X i)

lemma totalDegree_walshPolynomial {n:ℕ} (S:Finset (Fin n)):
    (walshPolynomial S).totalDegree ≤ S.card:=by
  unfold walshPolynomial
  apply (MvPolynomial.totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ _i∈S,1:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [sub_eq_add_neg]
      apply (MvPolynomial.totalDegree_add _ _).trans
      have h:(MvPolynomial.C (2:ℂ)*MvPolynomial.X i : MvPolynomial (Fin n) ℂ).totalDegree≤1:=by
        apply (MvPolynomial.totalDegree_mul _ _).trans
        simp
      simpa using h
    _=S.card:=by simp

lemma eval_walshPolynomial {n:ℕ} (S:Finset (Fin n)) (x:Fin n→Bool):
    MvPolynomial.eval (bitC x) (walshPolynomial S)=walshCharC S x:=by
  unfold walshPolynomial walshCharC walshChar
  rw [map_prod]
  push_cast
  apply Finset.prod_congr rfl
  intro i hi
  simp [bitC]
  cases x i <;> norm_num

theorem degree_iff_polynomial_restriction {n d:ℕ} (f:(Fin n→Bool)→ℂ):
    HasDegreeLe n d f ↔ ∃ P:MvPolynomial (Fin n) ℂ,
      P.totalDegree≤d ∧ ∀ x,f x=MvPolynomial.eval (bitC x) P:=by
  constructor
  · rintro ⟨c,hc,hf⟩
    refine ⟨∑ S:Finset (Fin n),MvPolynomial.C (c S)*walshPolynomial S, ?_,?_⟩
    · apply MvPolynomial.totalDegree_finsetSum_le
      intro S _
      by_cases hs:S.card≤d
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using (totalDegree_walshPolynomial S).trans hs)
      · rw [hc S (lt_of_not_ge hs),map_zero,zero_mul,MvPolynomial.totalDegree_zero]
        exact zero_le _
    · intro x
      rw [hf,map_sum]
      simp [eval_walshPolynomial]
  · rintro ⟨P,hP,hf⟩
    have he:f=(fun x=>MvPolynomial.eval (bitC x) P):=funext hf
    rw [he]
    exact polynomial_restriction_degree P hP

end
end R274
