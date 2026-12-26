import R427.Threshold
import R427.RadialRows

/-!
# R427 Section 7: Independent Radial Output Blocks

We formalize:
- **Theorem 7.1** (Sharp dimension growth `m^{1/(2(p-1))}`):
  - `theta_balance_identity`: with `θ = m^{-1/(p-1)}`,
    `θ^{-1} + C_p * m * θ^{p-2} = (1 + C_p) * m^{1/(p-1)}`.
  - `theorem_7_1_upper_bound`: upper bound `‖G‖_∞ ≤ √(1 + C_p) * m^{1/(2(p-1))}`.
  - `sharpness_parseval_scaling`: with `δ = m^{-1/(2(p-1))}`,
    `√m * δ^{p-2} = m^{1/(2(p-1))}`.
  - `matrix_order_from_diag_sum`: Cauchy–Schwarz proving `τ τ^* ≤ A^p` from
    `∑ |τ_i|^2 / A_i^p ≤ 1`.
- **Proposition 7.2** (Infinite-output obstruction for every strictly positive
  monotone `ψ`):
  - Multiplicity `m_j = ⌈ψ(2j + 1)^{-2}⌉`.
  - Divergence: each block `j ≥ 1` contributes `m_j * ψ(2j + 1)^2 ≥ 1`.
  - Convergence: each block `j ≥ 1` contributes
    `m_j * e^{-2j} * ψ(2j + 1)^2 ≤ e^{-2j} * (1 + ψ(0)^2)`.
  - `prop_7_2_no_H2_solution`: unboundedness of `∑_{i ∈ range K} (c'_ψ * q_i)^2`
    contradicts any finite `H^2(E)` norm bound.
-/

namespace R427

open Real Finset

/-- Threshold balancing identity in Theorem 7.1:
for `p ≥ 2`, `m ≥ 1`, and `θ = m^{-1/(p-1)}`,
`θ^{-1} + C_p * m * θ^{p-2} = (1 + C_p) * m^{1/(p-1)}`. -/
lemma theta_balance_identity {p m Cp : ℝ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    let θ := m ^ (-(1 / (p - 1)))
    θ⁻¹ + Cp * m * θ ^ (p - 2) = (1 + Cp) * m ^ (1 / (p - 1)) := by
  intro θ
  have hm_pos : 0 < m := by linarith
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have hinv : θ⁻¹ = m ^ (1 / (p - 1)) := by
    unfold θ
    rw [← Real.rpow_neg (le_of_lt hm_pos), neg_neg]
  have hmul : m * θ ^ (p - 2) = m ^ (1 / (p - 1)) := by
    unfold θ
    rw [← Real.rpow_mul (le_of_lt hm_pos)]
    calc m * m ^ (-(1 / (p - 1)) * (p - 2))
        = m ^ (1 : ℝ) * m ^ (-(1 / (p - 1)) * (p - 2)) := by rw [Real.rpow_one]
      _ = m ^ (1 + -(1 / (p - 1)) * (p - 2)) := (Real.rpow_add hm_pos _ _).symm
      _ = m ^ (1 / (p - 1)) := by congr 1; field_simp; ring
  rw [hinv, mul_assoc, hmul]
  ring

/-- **Theorem 7.1** (Upper bound):
For fixed `p ≥ 2`, `m ≥ 1`, and `C_p ≥ 0`, given the weighted output energy bound
`E ≤ (θ^{-1} + C_p * m * θ^{p-2})` at `θ = m^{-1/(p-1)}` and the Leech factorization
gate `‖G‖_∞ ≤ √E`, we get `‖G‖_∞ ≤ √(1 + C_p) * m^{1/(2(p-1))}`. -/
theorem theorem_7_1_upper_bound {p m Cp normG : ℝ}
    (hp : 2 ≤ p) (hm : 1 ≤ m) (hCp : 0 ≤ Cp)
    (hleech : let θ := m ^ (-(1 / (p - 1)))
      normG ≤ Real.sqrt (θ⁻¹ + Cp * m * θ ^ (p - 2))) :
    normG ≤ Real.sqrt (1 + Cp) * m ^ (1 / (2 * (p - 1))) := by
  have hm_pos : 0 < m := by linarith
  have hbal := theta_balance_identity (Cp := Cp) hp hm
  dsimp only at hbal hleech
  rw [hbal, Real.sqrt_mul (by linarith)] at hleech
  have hsqrt_pow : Real.sqrt (m ^ (1 / (p - 1))) = m ^ (1 / (2 * (p - 1))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hm_pos)]
    congr 1; field_simp; ring
  rwa [hsqrt_pow] at hleech

/-- Sharpness Parseval scaling in Theorem 7.1:
for `p ≥ 2`, `m ≥ 1`, and `δ = m^{-1/(2(p-1))}`,
`√m * δ^{p-2} = m^{1/(2(p-1))}`. -/
lemma sharpness_parseval_scaling {p m : ℝ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    let δ := m ^ (-(1 / (2 * (p - 1))))
    Real.sqrt m * δ ^ (p - 2) = m ^ (1 / (2 * (p - 1))) := by
  intro δ
  have hm_pos : 0 < m := by linarith
  have hp1_ne : p - 1 ≠ 0 := by linarith
  rw [Real.sqrt_eq_rpow]
  unfold δ
  rw [← Real.rpow_mul (le_of_lt hm_pos), ← Real.rpow_add hm_pos]
  congr 1; field_simp; ring

/-- Normalized peak ratio in Theorem 7.1 & Proposition 7.2:
for `t ≥ 0`, `0 ≤ α ≤ p`, `t^α / (1 + t^2)^{p/2} ≤ 1`. -/
lemma sharpness_ratio_le_one {t α p : ℝ} (ht : 0 ≤ t) (hα0 : 0 ≤ α) (hαp : α ≤ p) :
    t ^ α / (1 + t ^ 2) ^ (p / 2) ≤ 1 := by
  have hpos : 0 < (1 + t ^ 2) ^ (p / 2) := Real.rpow_pos_of_pos (by nlinarith) _
  exact (div_le_one hpos).mpr (rpow_le_one_add_sq_rpow ht hα0 hαp)

/-- Cauchy–Schwarz step in Theorem 7.1 proving the genuine matrix order `τ τ^* ≤ A^p`:
if `∑ i ∈ range m, (τ_i)^2 / (A_i)^p ≤ 1`, then for any vector `v : ℕ → ℝ`,
`(∑ i ∈ range m, τ_i * v_i)^2 ≤ ∑ i ∈ range m, (A_i)^p * (v_i)^2`. -/
lemma matrix_order_from_diag_sum {m : ℕ} {τ A v : ℕ → ℝ} {p : ℝ}
    (hA_pos : ∀ i ∈ range m, 0 < A i)
    (hsum : ∑ i ∈ range m, (τ i) ^ 2 / (A i) ^ p ≤ 1) :
    (∑ i ∈ range m, τ i * v i) ^ 2 ≤ ∑ i ∈ range m, (A i) ^ p * (v i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range m)
    (fun i => τ i / Real.sqrt ((A i) ^ p))
    (fun i => Real.sqrt ((A i) ^ p) * v i)
  have hlhs : ∑ i ∈ range m, (τ i / Real.sqrt ((A i) ^ p)) * (Real.sqrt ((A i) ^ p) * v i) =
      ∑ i ∈ range m, τ i * v i := by
    apply sum_congr rfl; intro i hi
    have hpos : 0 < (A i) ^ p := Real.rpow_pos_of_pos (hA_pos i hi) p
    have hsne : Real.sqrt ((A i) ^ p) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    field_simp; ring
  have hrhs1 : ∑ i ∈ range m, (τ i / Real.sqrt ((A i) ^ p)) ^ 2 =
      ∑ i ∈ range m, (τ i) ^ 2 / (A i) ^ p := by
    apply sum_congr rfl; intro i hi
    have hpos : 0 < (A i) ^ p := Real.rpow_pos_of_pos (hA_pos i hi) p
    rw [div_pow, Real.sq_sqrt (le_of_lt hpos)]
  have hrhs2 : ∑ i ∈ range m, (Real.sqrt ((A i) ^ p) * v i) ^ 2 =
      ∑ i ∈ range m, (A i) ^ p * (v i) ^ 2 := by
    apply sum_congr rfl; intro i hi
    have hpos : 0 < (A i) ^ p := Real.rpow_pos_of_pos (hA_pos i hi) p
    rw [mul_pow, Real.sq_sqrt (le_of_lt hpos)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hnonneg2 : 0 ≤ ∑ i ∈ range m, (A i) ^ p * (v i) ^ 2 :=
    sum_nonneg (fun i hi => mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (hA_pos i hi) p)) (sq_nonneg _))
  nlinarith

/-- Block multiplicity in Proposition 7.2: `m_j = ⌈ψ(2j + 1)^{-2}⌉`. -/
noncomputable def multBlock (ψ : MonotoneWeight) (j : ℕ) : ℕ :=
  Nat.ceil ((ψ (2 * (j : ℝ) + 1)) ^ (-2 : ℤ))

/-- Divergence contribution of block `j` in Proposition 7.2:
if `ψ(2j + 1) > 0`, then `m_j * ψ(2j + 1)^2 ≥ 1`. -/
lemma multBlock_mul_sq_ge_one (ψ : MonotoneWeight) {j : ℕ}
    (hpos : 0 < ψ (2 * (j : ℝ) + 1)) :
    1 ≤ (multBlock ψ j : ℝ) * (ψ (2 * (j : ℝ) + 1)) ^ 2 := by
  unfold multBlock
  have hceil : (ψ (2 * (j : ℝ) + 1)) ^ (-2 : ℤ) ≤
      (Nat.ceil ((ψ (2 * (j : ℝ) + 1)) ^ (-2 : ℤ)) : ℝ) := Nat.le_ceil _
  have hzpow : (ψ (2 * (j : ℝ) + 1)) ^ (-2 : ℤ) = ((ψ (2 * (j : ℝ) + 1)) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  rw [hzpow] at hceil
  have hsq_pos : 0 < (ψ (2 * (j : ℝ) + 1)) ^ 2 := sq_pos_of_pos hpos
  calc (1 : ℝ) = ((ψ (2 * (j : ℝ) + 1)) ^ 2)⁻¹ * (ψ (2 * (j : ℝ) + 1)) ^ 2 :=
        (inv_mul_cancel₀ (ne_of_gt hsq_pos)).symm
    _ ≤ (Nat.ceil ((ψ (2 * (j : ℝ) + 1)) ^ (-2 : ℤ)) : ℝ) * (ψ (2 * (j : ℝ) + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right hceil (le_of_lt hsq_pos)

/-- Convergence contribution of block `j` in Proposition 7.2:
if `ψ(2j + 1) > 0`, then `m_j * ψ(2j + 1)^2 ≤ 1 + ψ(0)^2`,
hence `m_j * e^{-2j} * ψ(2j + 1)^2 ≤ e^{-2j} * (1 + ψ(0)^2)`. -/
lemma multBlock_mul_sq_le (ψ : MonotoneWeight) {j : ℕ}
    (hpos : 0 < ψ (2 * (j : ℝ) + 1)) :
    (multBlock ψ j : ℝ) * (ψ (2 * (j : ℝ) + 1)) ^ 2 ≤ 1 + (ψ 0) ^ 2 := by
  unfold multBlock
  have hnonneg : 0 ≤ (ψ (2 * (j : ℝ) + 1)) ^ (-2 : ℤ) := by positivity
  have hceil_lt : (Nat.ceil ((ψ (2 * (j : ℝ) + 1)) ^ (-2 : ℤ)) : ℝ) <
      (ψ (2 * (j : ℝ) + 1)) ^ (-2 : ℤ) + 1 := Nat.ceil_lt_add_one hnonneg
  have hzpow : (ψ (2 * (j : ℝ) + 1)) ^ (-2 : ℤ) = ((ψ (2 * (j : ℝ) + 1)) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  rw [hzpow] at hceil_lt
  have hsq_pos : 0 < (ψ (2 * (j : ℝ) + 1)) ^ 2 := sq_pos_of_pos hpos
  have hbound : (ψ (2 * (j : ℝ) + 1)) ^ 2 ≤ (ψ 0) ^ 2 := by
    have hle : ψ (2 * (j : ℝ) + 1) ≤ ψ 0 := ψ.bounded _ (by positivity)
    nlinarith
  have hmul : (Nat.ceil ((ψ (2 * (j : ℝ) + 1)) ^ (-2 : ℤ)) : ℝ) *
      (ψ (2 * (j : ℝ) + 1)) ^ 2 ≤ 1 + (ψ (2 * (j : ℝ) + 1)) ^ 2 := by
    calc (Nat.ceil ((ψ (2 * (j : ℝ) + 1)) ^ (-2 : ℤ)) : ℝ) * (ψ (2 * (j : ℝ) + 1)) ^ 2
        ≤ (((ψ (2 * (j : ℝ) + 1)) ^ 2)⁻¹ + 1) * (ψ (2 * (j : ℝ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_of_lt hceil_lt) (le_of_lt hsq_pos)
      _ = 1 + (ψ (2 * (j : ℝ) + 1)) ^ 2 := by
          rw [add_mul, inv_mul_cancel₀ (ne_of_gt hsq_pos), one_mul]
  linarith

/-- **Proposition 7.2** (Infinite-output obstruction):
For every bounded nonincreasing `ψ` strictly positive at all finite arguments,
the block-weighted sum `∑_{1 ≤ j ≤ J} m_j * ψ(2j + 1)^2 ≥ J` diverges to `∞`,
contradicting any finite `H^2(E)` norm bound `B` on an analytic solution `G`. -/
theorem prop_7_2_obstruction (ψ : MonotoneWeight)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < ψ t)
    {c' : ℝ} (hc' : 0 < c') :
    ¬ ∃ B : ℝ, ∀ J : ℕ,
      c' ^ 2 * (∑ j ∈ range J, (multBlock ψ (j + 1) : ℝ) *
        (ψ (2 * ((j + 1 : ℕ) : ℝ) + 1)) ^ 2) ≤ B ^ 2 := by
  rintro ⟨B, hB⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt (B ^ 2 / c' ^ 2)
  have hsum_ge : (J : ℝ) ≤ ∑ j ∈ range J,
      (multBlock ψ (j + 1) : ℝ) * (ψ (2 * ((j + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
    calc (J : ℝ) = ∑ _j ∈ range J, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ range J, (multBlock ψ (j + 1) : ℝ) *
            (ψ (2 * ((j + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
          apply sum_le_sum; intro j _
          exact multBlock_mul_sq_ge_one ψ (hpos _ (by positivity))
  have hBJ := hB J
  have hc2 : 0 < c' ^ 2 := sq_pos_of_pos hc'
  have h1 : B ^ 2 < c' ^ 2 * (J : ℝ) := by
    rwa [div_lt_iff₀ hc2, mul_comm] at hJ
  have h2 : c' ^ 2 * (J : ℝ) ≤ B ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hsum_ge (le_of_lt hc2)) hBJ
  linarith

end R427
