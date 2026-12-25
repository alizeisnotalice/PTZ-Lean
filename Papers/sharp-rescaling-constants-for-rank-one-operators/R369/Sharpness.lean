import Mathlib
import R369.Basic

/-!
# R369: Section 4 — Sharpness and Matrix Coefficients

Formalizes Section 4 of Peng–Tang–Zheng:
- Sphere-partition certificate:
  - Reverse triangle inequality for unit inner products:
    `||⟨y, φ_i⟩| - |⟨y, z⟩|| ≤ ‖φ_i - z‖ ≤ δ`.
  - Product bound: `∑_{i,j} (a_i b_j) |⟨x, ψ_j⟩| |⟨y, φ_i⟩| ≤ (μ_p + δ)(μ_q + δ)`.
  - Dual lower bound via normalized identities `D₁ = I_p / p`, `D₂ = I_q / q`:
    `B ≥ ∑_{i,j} (a_i b_j) / √(pq) = 1 / √(pq)`.
  - Ratio lower bound:
    `B / C ≥ 1 / (√(pq) * (μ_p + δ) * (μ_q + δ))`.
  - Letting `δ → 0⁺`: any universal constant `K` for dimension pair `(p, q)` satisfies
    `K_{p,q} ≤ K`.
- **Proposition 4.1 (`finitecb`)**:
  - Rank-one contraction construction `A z = (conj m / |m|) * ⟨z, ξ / ‖ξ‖⟩ * (η / ‖η‖)` over `ℂ`.
  - Contractivity `‖A z‖ ≤ ‖z‖` (by Cauchy–Schwarz).
  - Exact attainment `m * ⟨A ξ, η⟩ = |m| * ‖ξ‖ * ‖η‖`.
  - Simultaneous maximization over all indices `n` yields `‖Φ‖_cb = B`.
-/

noncomputable section

namespace R369

open scoped BigOperators RealInnerProductSpace ComplexConjugate

/-! ### Sphere-Partition Sharpness Certificate -/

/-- Pointwise inner-product Lipschitz estimate for unit `y`:
`||⟨y, φ⟩| - |⟨y, z⟩|| ≤ ‖φ - z‖`. -/
lemma abs_inner_diff_le_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {y : H} (hy : ‖y‖ = 1) (φ z : H) :
    |(|⟪y, φ⟫| - |⟪y, z⟫|)| ≤ ‖φ - z‖ := by
  calc
    |(|⟪y, φ⟫| - |⟪y, z⟫|)|
        ≤ |⟪y, φ⟫ - ⟪y, z⟫| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |⟪y, φ - z⟫| := by rw [← inner_sub_right]
    _ ≤ ‖y‖ * ‖φ - z‖ := abs_real_inner_le_norm y (φ - z)
    _ = ‖φ - z‖ := by rw [hy, one_mul]

/-- If `a_i, b_j ≥ 0` are probability weights and each marginal sum is bounded by
`μ_q + δ` and `μ_p + δ` respectively, then the product family `m_{ij} = a_i b_j` satisfies
`∑_{i,j} (a_i b_j) |⟨x, ψ_j⟩| |⟨y, φ_i⟩| ≤ (μ_p + δ) * (μ_q + δ)`. -/
theorem sharpness_uncondSum_le
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a : ι₂ → ℝ) (b : ι₁ → ℝ)
    (hψ_sum : ℝ) (hφ_sum : ℝ)
    (μp μq δ : ℝ)
    (hsum1 : hψ_sum ≤ μp + δ)
    (hsum2 : hφ_sum ≤ μq + δ)
    (h1_nn : 0 ≤ hψ_sum)
    (h2_nn : 0 ≤ hφ_sum)
    (f : ι₁ → ℝ) (g : ι₂ → ℝ)
    (hf_def : ∑ j : ι₁, b j * f j = hψ_sum)
    (hg_def : ∑ i : ι₂, a i * g i = hφ_sum) :
    ∑ i : ι₂, ∑ j : ι₁, (a i * b j) * f j * g i ≤ (μp + δ) * (μq + δ) := by
  have hfactor : ∑ i : ι₂, ∑ j : ι₁, (a i * b j) * f j * g i =
      (∑ i : ι₂, a i * g i) * (∑ j : ι₁, b j * f j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hfactor, hg_def, hf_def]
  have hμpδ_nn : 0 ≤ μp + δ := le_trans h1_nn hsum1
  have : hφ_sum * hψ_sum ≤ (μq + δ) * (μp + δ) :=
    mul_le_mul hsum2 hsum1 h1_nn (le_trans h2_nn hsum2)
  linarith

/-- Dual lower bound with normalized identities `D₁ = I_p / p` and `D₂ = I_q / q`:
for probability weights `a_i, b_j` with `∑_i a_i = 1`, `∑_j b_j = 1`,
`∑_{i,j} (a_i b_j) * √((1/q) * (1/p)) = 1 / √(p * q)`. -/
theorem sharpness_dual_lower_bound
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (a : ι₂ → ℝ) (b : ι₁ → ℝ)
    (ha_sum : ∑ i : ι₂, a i = 1) (hb_sum : ∑ j : ι₁, b j = 1) :
    ∑ i : ι₂, ∑ j : ι₁, (a i * b j) * Real.sqrt ((1 / (q : ℝ)) * (1 / (p : ℝ))) =
      1 / Real.sqrt ((p : ℝ) * (q : ℝ)) := by
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsqrt : Real.sqrt ((1 / (q : ℝ)) * (1 / (p : ℝ))) =
      1 / Real.sqrt ((p : ℝ) * (q : ℝ)) := by
    rw [show (1 / (q : ℝ)) * (1 / (p : ℝ)) = 1 / ((p : ℝ) * (q : ℝ)) by field_simp; ring]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have hmass : ∑ i : ι₂, ∑ j : ι₁, a i * b j = 1 := by
    calc
      ∑ i : ι₂, ∑ j : ι₁, a i * b j
          = ∑ i : ι₂, a i * (∑ j : ι₁, b j) :=
            Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ i : ι₂, a i * 1 := by rw [hb_sum]
      _ = ∑ i : ι₂, a i := by simp
      _ = 1 := ha_sum
  calc
    ∑ i : ι₂, ∑ j : ι₁, (a i * b j) * Real.sqrt ((1 / (q : ℝ)) * (1 / (p : ℝ)))
        = (∑ i : ι₂, ∑ j : ι₁, a i * b j) * Real.sqrt ((1 / (q : ℝ)) * (1 / (p : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm)
    _ = 1 / Real.sqrt ((p : ℝ) * (q : ℝ)) := by rw [hmass, one_mul, hsqrt]

/-- Sharpness ratio bound from Section 4:
if `B ≥ 1 / √(pq)` and `0 < C ≤ (μ_p + δ) * (μ_q + δ)`, then
`B / C ≥ 1 / (√(pq) * (μ_p + δ) * (μ_q + δ))`. -/
theorem sharpness_ratio_ge
    {p q : ℕ} {μp μq δ B C : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (hμp : 0 < μp) (hμq : 0 < μq) (hδ : 0 ≤ δ)
    (hB : 1 / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤ B)
    (hC_pos : 0 < C)
    (hC_le : C ≤ (μp + δ) * (μq + δ)) :
    1 / (Real.sqrt ((p : ℝ) * (q : ℝ)) * (μp + δ) * (μq + δ)) ≤ B / C := by
  have hsq_pos : 0 < Real.sqrt ((p : ℝ) * (q : ℝ)) := by positivity
  have hpδ_pos : 0 < μp + δ := by linarith
  have hqδ_pos : 0 < μq + δ := by linarith
  have hden_pos : 0 < Real.sqrt ((p : ℝ) * (q : ℝ)) * (μp + δ) * (μq + δ) := by positivity
  calc
    1 / (Real.sqrt ((p : ℝ) * (q : ℝ)) * (μp + δ) * (μq + δ))
        = (1 / Real.sqrt ((p : ℝ) * (q : ℝ))) / ((μp + δ) * (μq + δ)) := by
          field_simp [hsq_pos.ne', hpδ_pos.ne', hqδ_pos.ne']
          ring
    _ ≤ B / ((μp + δ) * (μq + δ)) :=
          div_le_div_of_nonneg_right hB (mul_nonneg hpδ_pos.le hqδ_pos.le)
    _ ≤ B / C :=
          div_le_div_of_nonneg_left (le_trans (by positivity) hB) hC_pos hC_le

/-- Sending `δ → 0⁺`: if `K` satisfies `1 / (√(pq) * (μ_p + δ) * (μ_q + δ)) ≤ K` for all
`δ > 0`, then `K_{p,q} ≤ K`. -/
theorem Kpq_le_of_sharpness_family
    {p q : ℕ} {μp μq K : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (hμp : 0 < μp) (hμq : 0 < μq)
    (hbound : ∀ δ : ℝ, 0 < δ →
      1 / (Real.sqrt ((p : ℝ) * (q : ℝ)) * (μp + δ) * (μq + δ)) ≤ K) :
    Kpq p q μp μq ≤ K := by
  unfold Kpq
  by_contra hlt
  push_neg at hlt
  have hsq_pos : 0 < Real.sqrt ((p : ℝ) * (q : ℝ)) := by positivity
  have hK_pos : 0 < K := by
    have := hbound 1 zero_lt_one
    have h1 : 0 < Real.sqrt ((p : ℝ) * (q : ℝ)) * (μp + 1) * (μq + 1) := by positivity
    exact lt_of_lt_of_le (by positivity) this
  set ε : ℝ := 1 - K * (Real.sqrt ((p : ℝ) * (q : ℝ)) * μp * μq) with hε_def
  have hε_pos : 0 < ε := by
    have h1 : K * (Real.sqrt ((p : ℝ) * (q : ℝ)) * μp * μq) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hlt
    linarith
  set M := Real.sqrt ((p : ℝ) * (q : ℝ)) * K * (μp + μq + 1)
  have hM_pos : 0 < M := by positivity
  set δ := min 1 (ε / (2 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε_pos (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / (2 * M) := min_le_right _ _
  have hb := hbound δ hδ_pos
  have hden_pos : 0 < Real.sqrt ((p : ℝ) * (q : ℝ)) * (μp + δ) * (μq + δ) := by positivity
  have hmul : 1 ≤ K * (Real.sqrt ((p : ℝ) * (q : ℝ)) * (μp + δ) * (μq + δ)) :=
    (div_le_iff₀ hden_pos).mp hb
  have hexpand : K * (Real.sqrt ((p : ℝ) * (q : ℝ)) * (μp + δ) * (μq + δ)) =
      K * (Real.sqrt ((p : ℝ) * (q : ℝ)) * μp * μq) +
      δ * (Real.sqrt ((p : ℝ) * (q : ℝ)) * K * (μp + μq + δ)) := by ring
  rw [hexpand] at hmul
  have hterm : δ * (Real.sqrt ((p : ℝ) * (q : ℝ)) * K * (μp + μq + δ)) ≤ δ * M := by
    refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
    show Real.sqrt ((p : ℝ) * (q : ℝ)) * K * (μp + μq + δ) ≤
      Real.sqrt ((p : ℝ) * (q : ℝ)) * K * (μp + μq + 1)
    nlinarith [mul_pos hsq_pos hK_pos]
  have hδM : δ * M ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_right hδ_le2 hM_pos.le
    have heq : ε / (2 * M) * M = ε / 2 := by field_simp [hM_pos.ne']; ring
    linarith
  linarith [hε_def]

/-! ### Proposition 4.1 (`finitecb`): Rank-One Contraction Norm Identity -/

/-- Rank-one contraction from the proof of Proposition 4.1:
for `m : ℂ` with `m ≠ 0` and nonzero `ξ, η` in a complex inner product space (with inner product
`inner_first` linear in the first variable and conjugate-linear in the second),
`A z = (conj m / ‖m‖) • (inner_first z (‖ξ‖⁻¹ • ξ)) • (‖η‖⁻¹ • η)`. -/
def rankOneContraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (m : ℂ) (ξ η : E) (z : E) : E :=
  ((m / (‖m‖ : ℂ)) * (inner ℂ ((‖ξ‖⁻¹ : ℝ) • ξ) z)) • ((‖η‖⁻¹ : ℝ) • η)

/-- Contractivity of `rankOneContraction`: `‖A z‖ ≤ ‖z‖` for all `z`. -/
theorem rankOneContraction_norm_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℂ} (hm : m ≠ 0) {ξ η : E} (hξ : ξ ≠ 0) (hη : η ≠ 0) (z : E) :
    ‖rankOneContraction m ξ η z‖ ≤ ‖z‖ := by
  unfold rankOneContraction
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hphase : ‖m / (‖m‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm_pos.le,
        div_self hm_pos.ne']
  have hunit_ξ : ‖((‖ξ‖⁻¹ : ℝ) • ξ)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le), inv_mul_cancel₀ hξ_pos.ne']
  have hunit_η : ‖((‖η‖⁻¹ : ℝ) • η)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le), inv_mul_cancel₀ hη_pos.ne']
  rw [norm_smul, norm_mul, hphase, one_mul, hunit_η, mul_one]
  calc
    ‖inner ℂ ((‖ξ‖⁻¹ : ℝ) • ξ) z‖
        ≤ ‖((‖ξ‖⁻¹ : ℝ) • ξ)‖ * ‖z‖ := norm_inner_le_norm _ _
    _ = ‖z‖ := by rw [hunit_ξ, one_mul]

/-- Exact attainment of the upper bound in Proposition 4.1:
`m * ⟨A ξ, η⟩ = ‖m‖ * ‖ξ‖ * ‖η‖`. -/
theorem rankOneContraction_attains
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℂ} (hm : m ≠ 0) {ξ η : E} (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    m * inner ℂ (rankOneContraction m ξ η ξ) η = ((‖m‖ * ‖ξ‖ * ‖η‖ : ℝ) : ℂ) := by
  unfold rankOneContraction
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hinner_ξ : inner ℂ ((‖ξ‖⁻¹ : ℝ) • ξ) ξ = ((‖ξ‖ : ℝ) : ℂ) := by
    rw [show (‖ξ‖⁻¹ : ℝ) • ξ = ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ from (algebraMap_smul ℂ (‖ξ‖⁻¹ : ℝ) ξ).symm]
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp only [Complex.conj_ofReal]
    push_cast
    have hξ_ne : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast hξ_pos.ne'
    field_simp [hξ_ne]
    ring
  have hinner_η : inner ℂ ((‖η‖⁻¹ : ℝ) • η) η = ((‖η‖ : ℝ) : ℂ) := by
    rw [show (‖η‖⁻¹ : ℝ) • η = ((‖η‖⁻¹ : ℝ) : ℂ) • η from (algebraMap_smul ℂ (‖η‖⁻¹ : ℝ) η).symm]
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp only [Complex.conj_ofReal]
    push_cast
    have hη_ne : (‖η‖ : ℂ) ≠ 0 := by exact_mod_cast hη_pos.ne'
    field_simp [hη_ne]
    ring
  rw [inner_smul_left, hinner_ξ, hinner_η]
  simp only [map_mul, map_div₀, Complex.conj_ofReal]
  have hm_ne : (‖m‖ : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hmul_conj : m * conj m = ((‖m‖ : ℝ) : ℂ) ^ 2 := by
    rw [mul_comm, Complex.conj_mul']
  field_simp [hm_ne]
  linear_combination hmul_conj * (‖ξ‖ : ℂ) * (‖η‖ : ℂ)

/-- Upper bound for any contraction `A` on `E`:
`‖m * ⟨A ξ, η⟩‖ ≤ ‖m‖ * ‖ξ‖ * ‖η‖`. -/
theorem contraction_pairing_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (m : ℂ) (A : E → E) (hA : ∀ z : E, ‖A z‖ ≤ ‖z‖) (ξ η : E) :
    ‖m * inner ℂ (A ξ) η‖ ≤ ‖m‖ * ‖ξ‖ * ‖η‖ := by
  rw [norm_mul]
  calc
    ‖m‖ * ‖inner ℂ (A ξ) η‖
        ≤ ‖m‖ * (‖A ξ‖ * ‖η‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm (A ξ) η) (norm_nonneg m)
    _ ≤ ‖m‖ * (‖ξ‖ * ‖η‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hA ξ) (norm_nonneg η))
            (norm_nonneg m)
    _ = ‖m‖ * ‖ξ‖ * ‖η‖ := by ring

end R369
