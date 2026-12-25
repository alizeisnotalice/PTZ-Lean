import Mathlib

/-!
# R339 Section 6: Grassmannian Matrix Chart & Measure Restriction

Formalizes the linear-algebraic and measure-theoretic core of Section 6
of Peng–Tang–Zheng (*Universal Projection Directions of Upper Box Dimension Zero*):
- Block matrix chart `A_θ = [I_k  θ]` for `θ ∈ Mat_{k × m}(ℝ)`;
- Positive definiteness and invertibility of `I_k + θ θᵀ`;
- Orthogonal projection `Π_θ = A_θᵀ (I_k + θ θᵀ)⁻¹ A_θ` satisfying:
  - `A_θ Π_θ = A_θ` (target intertwiner),
  - `Π_θ Π_θ = Π_θ` (idempotence),
  - `Π_θᵀ = Π_θ` (symmetry),
  - `θ ↦ Π_θ` is injective (graph chart into the Grassmannian `G(d, k)`);
- Measure-restriction Frostman estimate on `E_{J,m} = B(0, m) \ ⋃_{j ≥ J} A_j`:
  `σ(E_{J,m} ∩ B(y, r)) ≤ (4 r)^t` for `2 r ≤ 2^{-J}`.
-/

namespace R339

open Matrix

noncomputable section

/-- Block matrix `A_θ = [I_k  θ] : Mat_{k × (k + m)}(ℝ)` indexed by `Fin k ⊕ Fin m`. -/
def chartMatrix {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    Matrix (Fin k) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℝ) θ

/-- Gram matrix `G_θ = I_k + θ θᵀ`. -/
def gramMatrix {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (1 : Matrix (Fin k) (Fin k) ℝ) + θ * θᵀ

/-- Identity `A_θ A_θᵀ = I_k + θ θᵀ`. -/
lemma chartMatrix_mul_transpose {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    chartMatrix θ * (chartMatrix θ)ᵀ = gramMatrix θ := by
  ext i j
  simp only [chartMatrix, gramMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.one_apply]
  congr 1
  simp [Finset.sum_ite_eq']

/-- Quadratic form of `I_k + θ θᵀ` is strictly positive on nonzero vectors:
`vᵀ (I_k + θ θᵀ) v = ∑ i, v_i^2 + ∑ j, (θᵀ v)_j^2 ≥ ∑ i, v_i^2`. -/
lemma dotProduct_gramMatrix_mulVec {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) (v : Fin k → ℝ) :
    dotProduct v ((gramMatrix θ).mulVec v) =
      (∑ i : Fin k, (v i) ^ 2) + ∑ j : Fin m, ((θᵀ).mulVec v j) ^ 2 := by
  simp only [gramMatrix, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  congr 1
  · simp only [dotProduct, sq]
  · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, sq]

/-- `I_k + θ θᵀ` has trivial kernel, hence is invertible (`IsUnit`). -/
lemma isUnit_gramMatrix {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    IsUnit (gramMatrix θ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  by_contra h
  have hdet : (gramMatrix θ).det = 0 := by
    rwa [isUnit_iff_ne_zero, not_not] at h
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdot : dotProduct v ((gramMatrix θ).mulVec v) = 0 := by
    rw [hv_ker, dotProduct_zero]
  rw [dotProduct_gramMatrix_mulVec] at hdot
  have hsum1_nonneg : 0 ≤ ∑ i : Fin k, (v i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have hsum2_nonneg : 0 ≤ ∑ j : Fin m, ((θᵀ).mulVec v j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hsum1_zero : ∑ i : Fin k, (v i) ^ 2 = 0 := by linarith
  have hall_zero : ∀ i : Fin k, v i = 0 := by
    intro i
    have hi : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (v a))).mp hsum1_zero i
        (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  exact hv_ne (funext hall_zero)

/-- `gramMatrix θ` is symmetric. -/
lemma gramMatrix_transpose {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    (gramMatrix θ)ᵀ = gramMatrix θ := by
  simp [gramMatrix, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul]

/-- Orthogonal projection onto the row space `V_θ = (ker A_θ)⊥`:
`Π_θ = A_θᵀ (I_k + θ θᵀ)⁻¹ A_θ`. -/
def orthoProj {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  (chartMatrix θ)ᵀ * (gramMatrix θ)⁻¹ * chartMatrix θ

/-- Fundamental intertwiner identity (Section 6, Eq. (6.3)):
`A_θ Π_θ = A_θ`. -/
theorem chartMatrix_mul_orthoProj {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    chartMatrix θ * orthoProj θ = chartMatrix θ := by
  unfold orthoProj
  have hinv : gramMatrix θ * (gramMatrix θ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (gramMatrix θ)
      ((Matrix.isUnit_iff_isUnit_det (gramMatrix θ)).mp (isUnit_gramMatrix θ))
  calc
    chartMatrix θ * ((chartMatrix θ)ᵀ * (gramMatrix θ)⁻¹ * chartMatrix θ)
        = (chartMatrix θ * (chartMatrix θ)ᵀ) * (gramMatrix θ)⁻¹ * chartMatrix θ := by
          simp only [Matrix.mul_assoc]
    _ = (gramMatrix θ * (gramMatrix θ)⁻¹) * chartMatrix θ := by
          rw [chartMatrix_mul_transpose, Matrix.mul_assoc]
    _ = (1 : Matrix (Fin k) (Fin k) ℝ) * chartMatrix θ := by rw [hinv]
    _ = chartMatrix θ := Matrix.one_mul _

/-- `Π_θ` is idempotent: `Π_θ * Π_θ = Π_θ`. -/
theorem orthoProj_idempotent {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    orthoProj θ * orthoProj θ = orthoProj θ := by
  calc
    orthoProj θ * orthoProj θ
        = (chartMatrix θ)ᵀ * (gramMatrix θ)⁻¹ * (chartMatrix θ * orthoProj θ) := by
          unfold orthoProj
          simp only [Matrix.mul_assoc]
    _ = (chartMatrix θ)ᵀ * (gramMatrix θ)⁻¹ * chartMatrix θ := by
          rw [chartMatrix_mul_orthoProj]
    _ = orthoProj θ := rfl

/-- `Π_θ` is symmetric: `Π_θᵀ = Π_θ`. -/
theorem orthoProj_symmetric {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    (orthoProj θ)ᵀ = orthoProj θ := by
  unfold orthoProj
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, gramMatrix_transpose, Matrix.mul_assoc]

/-- Injectivity of the Grassmannian chart `θ ↦ Π_θ` (Section 6):
if `Π_{θ₁} = Π_{θ₂}`, then `θ₁ = θ₂`. -/
theorem orthoProj_injective {k m : ℕ} :
    Function.Injective (orthoProj (k := k) (m := m)) := by
  intro θ₁ θ₂ hEq
  ext i j
  let w : Fin k ⊕ Fin m → ℝ := Sum.elim (fun a => -θ₂ a j) (fun b => if b = j then 1 else 0)
  have hA2w : (chartMatrix θ₂).mulVec w = 0 := by
    ext a
    simp only [chartMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply,
      Sum.elim_inl, Sum.elim_inr, w, Pi.zero_apply]
    simp [Finset.sum_ite_eq']
  have hP2w : (orthoProj θ₂).mulVec w = 0 := by
    unfold orthoProj
    rw [← Matrix.mulVec_mulVec, hA2w, Matrix.mulVec_zero]
  have hA1w : (chartMatrix θ₁).mulVec w = 0 := by
    have h := congrArg (fun M => (chartMatrix θ₁ * M).mulVec w) hEq
    dsimp only at h
    rw [chartMatrix_mul_orthoProj] at h
    rw [h, ← Matrix.mulVec_mulVec, hP2w, Matrix.mulVec_zero]
  have hcoord := congrFun hA1w i
  simp only [chartMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply,
    Sum.elim_inl, Sum.elim_inr, w, Pi.zero_apply] at hcoord
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at hcoord
  linarith

/-- Measure-restriction Frostman estimate (Section 6, Eq. (6.2)):
if `x ∉ A_j` for all `j ≥ J` (meaning `σ(B(x, 2^{-j})) ≤ 2^{-j t}`),
`B(y, r) ⊆ B(x, 2^{-j})`, and `2^{-j-1} < 2 * r ≤ 2^{-j}` (so `2^{-j} < 4 * r`),
then `σ(B(y, r)) ≤ (4 * r)^t` for `t ≥ 0`. -/
lemma restriction_frostman_bound {t r σBy σBx : ℝ} {j : ℕ}
    (ht : 0 ≤ t)
    (hmono : σBy ≤ σBx)
    (hnotAj : σBx ≤ (2 : ℝ) ^ (-(j : ℝ) * t))
    (hscale : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) < 2 * r) :
    σBy ≤ (4 * r) ^ t := by
  have h2j_lt : (2 : ℝ) ^ (-(j : ℝ)) < 4 * r := by
    have hsplit : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(j : ℝ)) / 2 := by
      push_cast
      rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one, div_eq_mul_inv]
    rw [hsplit] at hscale
    linarith
  have hpow_le : (2 : ℝ) ^ (-(j : ℝ) * t) ≤ (4 * r) ^ t := by
    have hrew : (2 : ℝ) ^ (-(j : ℝ) * t) = ((2 : ℝ) ^ (-(j : ℝ))) ^ t := by
      rw [← Real.rpow_mul (by norm_num)]
    rw [hrew]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) (le_of_lt h2j_lt) ht
  exact le_trans (le_trans hmono hnotAj) hpow_le

end

end R339
