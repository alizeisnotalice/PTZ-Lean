import R506.Deletion
import Mathlib.Algebra.BigOperators.Option
noncomputable section
open scoped BigOperators
namespace PTZ.R506
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weight (s : Signs ι) (b:ℝ) : Option ι → ℝ
  | none => 1
  | some i => sign s i * b

def form (l : Option ι → ℝ) (C : Option ι → Option ι → ℝ) :=
  ∑ i, ∑ j, l i * l j * C i j

theorem form_parts (s:Signs ι) (b:ℝ) (C:Option ι→Option ι→ℝ) (hs:∀ i, C none (some i) = C (some i) none) :
    form (weight s b) C = C none none +
      (∑ i, 2*(sign s i*C none (some i))*b) +
      (∑ i, ∑ j, ((sign s i*sign s j)*C (some i) (some j))*b^2) := by
  simp only [form,Fintype.sum_option,weight,one_mul,mul_one,Finset.sum_add_distrib]
  simp_rw [← hs]
  have a : (∑ i, 2*(sign s i*C none (some i))*b) = 2* ∑ i, (sign s i*b)*C none (some i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have t : (∑ i, ∑ j, ((sign s i*sign s j)*C (some i) (some j))*b^2) =
     ∑ i, ∑ j, (sign s i*b)*(sign s j*b)*C (some i) (some j) := by
    congr 1; ext i; apply Finset.sum_congr rfl; intro j _; ring
  rw [a,t]; ring

theorem sat_total_nonneg (b:ℝ) (B:ι→ι→ℝ) (D:ι→ι→ι→ℝ)
    (hdiag:∀ s i, 0≤afterDeletion (B i i) (D i i) s) :
    0 ≤ ∑ s:Signs ι, ∑ i, ∑ j, ((sign s i*sign s j)*
      afterDeletion (B i j) (D i j) s)*b^2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg; intro j _
  by_cases hij : i=j
  · subst j; apply Finset.sum_nonneg; intro s _
    exact mul_nonneg (mul_nonneg (mul_self_nonneg _) (hdiag s i)) (sq_nonneg _)
  · rw [← Finset.sum_mul,signed_mixed_response i j hij,zero_mul]

theorem signed_form_gain (b:ℝ) (B:Option ι→Option ι→ℝ) (D:Option ι→Option ι→ι→ℝ)
    (hs:∀ (s:Signs ι) i, afterDeletion (B none (some i)) (D none (some i)) s =
      afterDeletion (B (some i) none) (D (some i) none) s)
    (hd:∀ (s:Signs ι) i, 0 ≤ afterDeletion (B i i) (D i i) s) :
    -(Fintype.card (Signs ι):ℝ) * (∑ i, D none (some i) i * b) ≤
    ∑ s:Signs ι, form (weight s b) (fun i j => afterDeletion (B i j) (D i j) s) := by
  have heq := fun s:Signs ι => form_parts s b (fun i j => afterDeletion (B i j) (D i j) s) (hs s)
  simp_rw [heq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have ht := sat_total_nonneg b (fun i j=>B (some i) (some j))
    (fun i j=>D (some i) (some j)) (fun s i=>hd s (some i))
  have hn := Finset.sum_nonneg (s:=Finset.univ) (fun s _=>hd s none)
  have he : (∑ s:Signs ι, ∑ i, 2*(sign s i *
        afterDeletion (B none (some i)) (D none (some i)) s)*b) =
      -(Fintype.card (Signs ι):ℝ) * (∑ i, D none (some i) i*b) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_mul,← Finset.mul_sum,signed_first_response]
    ring
  linarith

end PTZ.R506
