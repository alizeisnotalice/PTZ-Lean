import R17.DyadicHats

namespace R17
open Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1100000

def childShift (j:Fin 3):ℤ := if j=0 then -1 else if j=1 then 0 else 1
def childWeight (j:Fin 3):ℝ := if j=1 then 1 else 1/2
lemma childWeight_pos (j:Fin 3):0<childWeight j := by unfold childWeight;split_ifs <;> norm_num
lemma childShift_abs_le (j:Fin 3):|((childShift j:ℤ):ℝ)|≤1 := by
  fin_cases j <;> norm_num [childShift]

/-- Literal scaled 1D hat refinement at every real point. -/
theorem hat_scaled_refine {s:ℝ} (hs:s≠0) (p:ℤ) (x:ℝ) :
    hat (x/s-p)=∑ j:Fin 3, childWeight j*hat (x/(s/2)-((2*p+childShift j:ℤ):ℝ)) := by
  rw [Fin.sum_univ_three]
  have h0 : (0:Fin 3) ≠ 1 := by decide
  have h1 : (1:Fin 3) ≠ 0 := by decide
  have h2 : (2:Fin 3) ≠ 0 := by decide
  have h3 : (2:Fin 3) ≠ 1 := by decide
  simp [childWeight,childShift,h0,h1,h2,h3,Int.cast_add,Int.cast_mul]
  have h : x/(s/2)=2*(x/s) := by field_simp <;> ring
  rw [h]
  have ha : 2*(x/s)-(2*(p:ℝ)+(-1))=2*(x/s-p)+1 := by ring
  have hb : 2*(x/s)-(2*(p:ℝ))=2*(x/s-p) := by ring
  have hc : 2*(x/s)-(2*(p:ℝ)+1)=2*(x/s-p)-1 := by ring
  rw [ha,hb,hc]
  linarith [hat_dyadic_refine (x/s-p)]

/-- The actual multidimensional product hat of source §4.1. -/
def tensorHat {d:ℕ} (s:ℝ) (p:Fin d→ℤ) (x:X d):ℝ :=
    ∏ i,hat (x i/s-p i)

def fineChild {d:ℕ} (p:Fin d→ℤ) (j:Fin d→Fin 3):Fin d→ℤ :=
  fun i=>2*p i+childShift (j i)
def fineWeight {d:ℕ} (j:Fin d→Fin 3):ℝ := ∏ i,childWeight (j i)

theorem tensorHat_nonneg {d:ℕ} (s:ℝ) (p:Fin d→ℤ) (x:X d) :
    0≤tensorHat s p x :=
  prod_nonneg (fun _ _=>hat_nonneg _)

theorem fineWeight_nonneg {d:ℕ} (j:Fin d→Fin 3):0≤fineWeight j :=
  prod_nonneg (fun _ _=>(childWeight_pos _).le)

/-- Exact tensor-product adjacent-level refinement, not an abstract λ
hypothesis. Every fine child center has the source interpolation weight. -/
theorem tensorHat_refine {d:ℕ} {s:ℝ} (hs:s≠0) (p:Fin d→ℤ) (x:X d) :
    tensorHat s p x=∑ j:Fin d→Fin 3, fineWeight j*tensorHat (s/2) (fineChild p j) x := by
  unfold tensorHat
  simp_rw [hat_scaled_refine hs (p _) (x _)]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro j hj
  simp only [fineWeight,fineChild,prod_mul_distrib]

/-- Fine-level hat nonzero implies parent hat nonzero. Hence the
topological support of the fine hat lies in the topological support of
the true parent, used for genuine zero-mass cancellations. -/
theorem fineHat_support_subset {d:ℕ} {s:ℝ} (hs:0<s) (p:Fin d→ℤ)
    (j:Fin d→Fin 3) :
    Function.support (tensorHat (s/2) (fineChild p j)) ⊆
      Function.support (tensorHat s p) := by
  intro x hx
  change (∏ i,hat (x i/(s/2)-(fineChild p j i)))≠0 at hx
  change (∏ i,hat (x i/s-p i))≠0
  apply prod_ne_zero_iff.mpr
  intro i hi
  have hn := (prod_ne_zero_iff.mp hx) i hi
  have hf : |x i/(s/2)-(fineChild p j i)|<1 := by
    by_contra! H
    exact hn (hat_eq_zero_of_one_le_abs H)
  have he : x i/s-p i=(1/2:ℝ)*(x i/(s/2)-(fineChild p j i))+
      (1/2:ℝ)*(childShift (j i):ℤ) := by
    dsimp [fineChild];push_cast;field_simp [hs.ne'];ring
  have hh : |x i/s-p i|<1 := by
    rw [he]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    nlinarith [childShift_abs_le (j i)]
  unfold hat
  exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hh) (le_max_right _ _))

theorem fineHat_tsupport_subset {d:ℕ} {s:ℝ} (hs:0<s) (p:Fin d→ℤ)
    (j:Fin d→Fin 3) :
    tsupport (tensorHat (s/2) (fineChild p j))⊆tsupport (tensorHat s p) :=
  closure_mono (fineHat_support_subset hs p j)

end
end R17
