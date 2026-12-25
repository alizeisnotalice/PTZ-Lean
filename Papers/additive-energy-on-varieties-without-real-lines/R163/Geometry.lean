import Mathlib

/-!
# Geometric Applications: Varieties Without Real Lines

Proofs that the unit sphere and the elliptic paraboloid in `ℝⁿ` contain no
real affine line `{p + t • v | t ∈ ℝ}` with `v ≠ 0`.
-/

namespace R163

open scoped BigOperators

/-- A subset `S ⊆ ℝᵐ` contains a real affine line if there exist `p, v ∈ ℝᵐ` with `v ≠ 0`
such that `p + t • v ∈ S` for all `t ∈ ℝ`. -/
def ContainsRealLine {m : ℕ} (S : Set (Fin m → ℝ)) : Prop :=
  ∃ (p v : Fin m → ℝ), v ≠ 0 ∧ ∀ t : ℝ, p + t • v ∈ S

/-- The unit sphere `{x ∈ ℝⁿ : ∑ xᵢ² = 1}`. -/
def unitSphere (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∑ i : Fin n, (x i) ^ 2 = 1}

/-- The elliptic paraboloid `{x ∈ ℝⁿ⁺¹ : xₙ = ∑_{i < n} xᵢ²}`. -/
def ellipticParaboloid (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | x (Fin.last n) = ∑ i : Fin n, (x i.castSucc) ^ 2}

/-- The unit sphere contains no real affine line. -/
theorem unitSphere_no_real_line (n : ℕ) : ¬ ContainsRealLine (unitSphere n) := by
  rintro ⟨p, v, hv, hline⟩
  have h0 : ∑ i : Fin n, (p i) ^ 2 = 1 := by
    simpa [unitSphere] using hline 0
  have h1 : ∑ i : Fin n, (p i + v i) ^ 2 = 1 := by
    simpa [unitSphere] using hline 1
  have hm1 : ∑ i : Fin n, (p i - v i) ^ 2 = 1 := by
    simpa [unitSphere, sub_eq_add_neg] using hline (-1)
  have hsum : ∑ i : Fin n, (v i) ^ 2 = 0 := by
    have hadd : ∑ i : Fin n, ((p i + v i) ^ 2 + (p i - v i) ^ 2 - 2 * (p i) ^ 2) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, hm1, h0]
      ring
    have heq : ∑ i : Fin n, ((p i + v i) ^ 2 + (p i - v i) ^ 2 - 2 * (p i) ^ 2) =
        2 * ∑ i : Fin n, (v i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hv0 : v = 0 := by
    funext i
    have hi : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  exact hv hv0

/-- The elliptic paraboloid contains no real affine line. -/
theorem ellipticParaboloid_no_real_line (n : ℕ) : ¬ ContainsRealLine (ellipticParaboloid n) := by
  rintro ⟨p, v, hv, hline⟩
  have h0 : p (Fin.last n) = ∑ i : Fin n, (p i.castSucc) ^ 2 := by
    simpa [ellipticParaboloid] using hline 0
  have h1 : p (Fin.last n) + v (Fin.last n) = ∑ i : Fin n, (p i.castSucc + v i.castSucc) ^ 2 := by
    simpa [ellipticParaboloid] using hline 1
  have hm1 : p (Fin.last n) - v (Fin.last n) = ∑ i : Fin n, (p i.castSucc - v i.castSucc) ^ 2 := by
    simpa [ellipticParaboloid, sub_eq_add_neg] using hline (-1)
  have hsum : ∑ i : Fin n, (v i.castSucc) ^ 2 = 0 := by
    have hadd : ∑ i : Fin n,
        ((p i.castSucc + v i.castSucc) ^ 2 + (p i.castSucc - v i.castSucc) ^ 2 -
          2 * (p i.castSucc) ^ 2) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← h1, ← hm1, ← h0]
      ring
    have heq : ∑ i : Fin n,
        ((p i.castSucc + v i.castSucc) ^ 2 + (p i.castSucc - v i.castSucc) ^ 2 -
          2 * (p i.castSucc) ^ 2) = 2 * ∑ i : Fin n, (v i.castSucc) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hv_horiz : ∀ i : Fin n, v i.castSucc = 0 := by
    intro i
    have hi : (v i.castSucc) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j.castSucc))).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hv_last : v (Fin.last n) = 0 := by
    have h1' : p (Fin.last n) + v (Fin.last n) = ∑ i : Fin n, (p i.castSucc) ^ 2 := by
      simpa [hv_horiz] using h1
    linarith
  have hv0 : v = 0 := by
    funext j
    refine Fin.lastCases hv_last hv_horiz j
  exact hv hv0

end R163
