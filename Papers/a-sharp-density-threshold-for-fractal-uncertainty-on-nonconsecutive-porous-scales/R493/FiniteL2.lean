import Mathlib
namespace R493
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def finiteL2 {ι : Type*} (s : Finset ι) (a : ι→ℝ) : ℝ :=
  Real.sqrt (∑ j ∈ s,(a j)^2)

lemma finiteL2_nonneg {ι : Type*} (s : Finset ι) (a : ι→ℝ) : 0 ≤ finiteL2 s a := Real.sqrt_nonneg _

lemma finiteL2_mono {ι : Type*} (s : Finset ι) (a b : ι→ℝ)
    (ha : ∀ i ∈ s,0 ≤ a i) (hab : ∀ i ∈ s,a i ≤ b i) :
    finiteL2 s a ≤ finiteL2 s b := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [mul_nonneg (ha i hi) (sub_nonneg.mpr (hab i hi)),
    mul_nonneg (sub_nonneg.mpr (hab i hi)) (sub_nonneg.mpr (hab i hi))]

lemma finiteL2_mul {ι : Type*} (s : Finset ι) (a : ι→ℝ) (c : ℝ) (hc : 0 ≤ c) :
    finiteL2 s (fun i=>c*a i)=c*finiteL2 s a := by
  unfold finiteL2
  simp_rw [mul_pow]
  rw [←Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]

lemma finiteL2_norm_eq {ι : Type*} (s : Finset ι) (a : ι→ℝ) :
    ‖(WithLp.equiv 2 (s→ℝ)).symm (fun i:s=>a i)‖=finiteL2 s a := by
  rw [EuclideanSpace.norm_eq]
  unfold finiteL2
  congr 1
  simp only [Real.norm_eq_abs,sq_abs]
  exact Finset.sum_attach s (fun i=>a i ^ 2)

lemma finiteL2_triangle {ι : Type*} (s : Finset ι) (a b : ι→ℝ) :
    finiteL2 s (fun i=>a i+b i) ≤ finiteL2 s a+finiteL2 s b := by
  let A : EuclideanSpace ℝ s := (WithLp.equiv 2 (s→ℝ)).symm (fun i:s=>a i)
  let B : EuclideanSpace ℝ s := (WithLp.equiv 2 (s→ℝ)).symm (fun i:s=>b i)
  have heq : A+B=(WithLp.equiv 2 (s→ℝ)).symm (fun i:s=>a i+b i) := rfl
  have hh := norm_add_le A B
  calc
    _ = ‖A+B‖ := by rw [heq]; exact (finiteL2_norm_eq s (fun i=>a i+b i)).symm
    _ ≤ ‖A‖+‖B‖ := hh
    _ = _ := by rw [show ‖A‖=finiteL2 s a from finiteL2_norm_eq s a,
      show ‖B‖=finiteL2 s b from finiteL2_norm_eq s b]

lemma finiteL2_sqrt {ι : Type*} (s : Finset ι) (a : ι→ℝ) (ha : ∀ i ∈ s,0 ≤ a i) :
    finiteL2 s (fun i=>Real.sqrt (a i))=Real.sqrt (∑ i ∈ s,a i) := by
  unfold finiteL2
  congr 1
  exact Finset.sum_congr rfl fun i hi=>Real.sq_sqrt (ha i hi)

end
end R493
