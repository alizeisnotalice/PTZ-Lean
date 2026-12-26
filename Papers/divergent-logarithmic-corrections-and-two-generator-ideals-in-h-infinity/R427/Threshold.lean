import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# R427 Section 1: The Logarithmic Threshold Function

We define the monotone weight class `MonotoneWeight ψ` (bounded, nonnegative,
nonincreasing on `[0, ∞)`), the threshold function
`Phi ψ s = s^2 * ψ (Real.log (s ^ (-2)))` for `0 < s ≤ 1` and `Phi ψ 0 = 0`,
and establish:
- `Phi_nonneg` and `Phi_mono` on `[0, 1]`.
- `pos_of_tail_divergent`: divergence implies `ψ t > 0` for all `t ≥ 0`.
- `arith_prog_sum_unbounded`: divergence of the tail implies unboundedness of
  the arithmetic-progression partial sums `∑ k ∈ range K, ψ ((2 * k + 5) * L)`.
-/

namespace R427

open Real Finset

/-- A bounded, nonnegative, nonincreasing weight function on `[0, ∞)`. -/
structure MonotoneWeight where
  toFun : ℝ → ℝ
  nonneg : ∀ t, 0 ≤ t → 0 ≤ toFun t
  antitone : ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → toFun t ≤ toFun s
  bounded : ∀ t, 0 ≤ t → toFun t ≤ toFun 0

instance : CoeFun MonotoneWeight (fun _ => ℝ → ℝ) := ⟨MonotoneWeight.toFun⟩

/-- A weight has divergent arithmetic-progression sums (implied by `∫_0^∞ ψ = ∞`). -/
def MonotoneWeight.HasDivergentIntegral (ψ : MonotoneWeight) : Prop :=
  ∀ M : ℝ, ∃ n : ℕ, M ≤ ∑ k ∈ range n, ψ (k : ℝ)

/-- From divergence (as formalized by unbounded unit-step Riemann upper sums,
which are an upper bound for `∫_0^n ψ`), `ψ t > 0` at every finite `t ≥ 0`. -/
theorem MonotoneWeight.pos_of_divergent (ψ : MonotoneWeight) (hdiv : ψ.HasDivergentIntegral)
    {t : ℝ} (ht : 0 ≤ t) : 0 < ψ t := by
  by_contra h
  push_neg at h
  have hzero : ψ t = 0 := le_antisymm h (ψ.nonneg t ht)
  obtain ⟨m, hm⟩ := exists_nat_ge t
  have hvanish : ∀ k : ℕ, m ≤ k → ψ (k : ℝ) = 0 := by
    intro k hk
    have htk : t ≤ (k : ℝ) := le_trans hm (by exact_mod_cast hk)
    exact le_antisymm (hzero ▸ ψ.antitone ht htk) (ψ.nonneg _ (Nat.cast_nonneg k))
  set B : ℝ := ∑ k ∈ range m, ψ (k : ℝ)
  obtain ⟨n, hn⟩ := hdiv (B + 1)
  have hle : ∑ k ∈ range n, ψ (k : ℝ) ≤ B := by
    calc ∑ k ∈ range n, ψ (k : ℝ)
        ≤ ∑ k ∈ range (max n m), ψ (k : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left n m))
          intro k _ _; exact ψ.nonneg _ (Nat.cast_nonneg k)
      _ = ∑ k ∈ range m, ψ (k : ℝ) := by
          symm
          apply sum_subset (range_mono (le_max_right n m))
          intro k _ hk
          have hmk : m ≤ k := by
            simp only [mem_range, not_lt] at hk
            exact hk
          exact hvanish k hmk
  linarith

/-- For any `L > 0`, divergence implies the arithmetic-progression sum
`∑ k ∈ range K, ψ ((2 * k + 5) * L)` is unbounded. -/
theorem MonotoneWeight.ap_sum_unbounded (ψ : MonotoneWeight) (hdiv : ψ.HasDivergentIntegral)
    {L : ℝ} (hL : 0 < L) (M : ℝ) :
    ∃ K : ℕ, M ≤ ∑ k ∈ range K, ψ ((2 * (k : ℝ) + 5) * L) := by
  -- Step size `D = 2 * L`; pick integer `step ≥ 2 * L`
  set step : ℕ := Nat.ceil (2 * L)
  have hstep_pos : 0 < step := Nat.ceil_pos.mpr (by linarith)
  have hstep_ge : 2 * L ≤ (step : ℝ) := Nat.le_ceil _
  set offset : ℕ := Nat.ceil (5 * L)
  set B0 : ℝ := ∑ j ∈ range offset, ψ (j : ℝ)
  obtain ⟨n, hn⟩ := hdiv (B0 + (step : ℝ) * (max M 0))
  refine ⟨n, ?_⟩
  have htail : (step : ℝ) * (max M 0) ≤ ∑ j ∈ range n, ψ ((offset + j : ℕ) : ℝ) := by
    have hsplit : ∑ j ∈ range (offset + n), ψ (j : ℝ) =
        B0 + ∑ j ∈ range n, ψ ((offset + j : ℕ) : ℝ) := by
      rw [sum_range_add]
    have hmono : ∑ j ∈ range n, ψ (j : ℝ) ≤ ∑ j ∈ range (offset + n), ψ (j : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left n offset))
      intro j _ _; exact ψ.nonneg _ (Nat.cast_nonneg j)
    linarith
  have hblock : ∑ j ∈ range n, ψ ((offset + j : ℕ) : ℝ) ≤
      (step : ℝ) * ∑ k ∈ range n, ψ ((2 * (k : ℝ) + 5) * L) := by
    calc ∑ j ∈ range n, ψ ((offset + j : ℕ) : ℝ)
        ≤ ∑ k ∈ range n, ∑ r ∈ range step, ψ ((offset + k * step + r : ℕ) : ℝ) := by
          have hsub : ∑ j ∈ range n, ψ ((offset + j : ℕ) : ℝ) ≤
              ∑ j ∈ range (n * step), ψ ((offset + j : ℕ) : ℝ) := by
            apply sum_le_sum_of_subset_of_nonneg
            · apply range_mono
              exact Nat.le_mul_of_pos_right n hstep_pos
            · intro j _ _; exact ψ.nonneg _ (Nat.cast_nonneg _)
          calc ∑ j ∈ range n, ψ ((offset + j : ℕ) : ℝ)
              ≤ ∑ j ∈ range (n * step), ψ ((offset + j : ℕ) : ℝ) := hsub
            _ = ∑ k ∈ range n, ∑ r ∈ range step, ψ ((offset + k * step + r : ℕ) : ℝ) := by
                clear hsub htail hn
                induction n with
                | zero => simp
                | succ m ih =>
                  rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
                  congr 1
                  apply sum_congr rfl
                  intro r _; congr 1; ring
      _ ≤ ∑ k ∈ range n, ∑ _r ∈ range step, ψ ((2 * (k : ℝ) + 5) * L) := by
          apply sum_le_sum; intro k _
          apply sum_le_sum; intro r _
          apply ψ.antitone (by positivity)
          have h1 : 5 * L ≤ (offset : ℝ) := Nat.le_ceil _
          have h2 : (k : ℝ) * (2 * L) ≤ (k : ℝ) * (step : ℝ) :=
            mul_le_mul_of_nonneg_left hstep_ge (Nat.cast_nonneg k)
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) r]
      _ = (step : ℝ) * ∑ k ∈ range n, ψ ((2 * (k : ℝ) + 5) * L) := by
          rw [mul_sum]
          apply sum_congr rfl; intro k _
          simp
  have hstep_rpos : (0 : ℝ) < (step : ℝ) := Nat.cast_pos.mpr hstep_pos
  have hle_max : max M 0 ≤ ∑ k ∈ range n, ψ ((2 * (k : ℝ) + 5) * L) := by
    nlinarith
  exact le_trans (le_max_left M 0) hle_max

/-- The logarithmic threshold function:
`Φ(s) = s^2 * ψ(log(s^{-2}))` for `0 < s ≤ 1`, and `Φ(0) = 0`. -/
noncomputable def Phi (ψ : MonotoneWeight) (s : ℝ) : ℝ :=
  if 0 < s then s ^ 2 * ψ (Real.log ((s ^ 2)⁻¹)) else 0

@[simp]
lemma Phi_zero (ψ : MonotoneWeight) : Phi ψ 0 = 0 := by
  simp [Phi]

lemma Phi_of_pos (ψ : MonotoneWeight) {s : ℝ} (hs : 0 < s) :
    Phi ψ s = s ^ 2 * ψ (Real.log ((s ^ 2)⁻¹)) := by
  simp [Phi, hs]

lemma log_inv_sq_nonneg {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    0 ≤ Real.log ((s ^ 2)⁻¹) := by
  apply Real.log_nonneg
  have hsq : s ^ 2 ≤ 1 := by nlinarith
  have hsq_pos : 0 < s ^ 2 := by positivity
  exact (one_le_inv₀ hsq_pos).mpr hsq

lemma Phi_nonneg (ψ : MonotoneWeight) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ Phi ψ s := by
  unfold Phi
  split_ifs with h
  · exact mul_nonneg (sq_nonneg s) (ψ.nonneg _ (log_inv_sq_nonneg h hs1))
  · exact le_rfl

lemma Phi_pos (ψ : MonotoneWeight) (hdiv : ψ.HasDivergentIntegral)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    0 < Phi ψ s := by
  rw [Phi_of_pos ψ hs0]
  exact mul_pos (sq_pos_of_pos hs0) (ψ.pos_of_divergent hdiv (log_inv_sq_nonneg hs0 hs1))

/-- `Phi ψ` is nondecreasing on `[0, 1]`. -/
theorem Phi_mono (ψ : MonotoneWeight) {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    Phi ψ s ≤ Phi ψ t := by
  by_cases hs : 0 < s
  · have ht : 0 < t := lt_of_lt_of_le hs hst
    rw [Phi_of_pos ψ hs, Phi_of_pos ψ ht]
    have hsq_le : s ^ 2 ≤ t ^ 2 := by nlinarith
    have hsq_s_pos : 0 < s ^ 2 := by positivity
    have hinv_le : (t ^ 2)⁻¹ ≤ (s ^ 2)⁻¹ := inv_anti₀ hsq_s_pos hsq_le
    have hlog_le : Real.log ((t ^ 2)⁻¹) ≤ Real.log ((s ^ 2)⁻¹) :=
      Real.log_le_log (by positivity) hinv_le
    have hpsi_le : ψ (Real.log ((s ^ 2)⁻¹)) ≤ ψ (Real.log ((t ^ 2)⁻¹)) :=
      ψ.antitone (log_inv_sq_nonneg ht ht1) hlog_le
    exact mul_le_mul hsq_le hpsi_le (ψ.nonneg _ (log_inv_sq_nonneg hs (le_trans hst ht1)))
      (sq_nonneg t)
  · have hsz : s = 0 := le_antisymm (le_of_not_gt hs) hs0
    subst hsz
    rw [Phi_zero]
    exact Phi_nonneg ψ (le_trans hs0 hst) ht1

/-- Convenient reformulation: if `s ∈ (0, 1]` and `log(s^{-2}) ≤ u`, then
`s^2 * ψ(u) ≤ Phi ψ s`. -/
lemma sq_mul_psi_le_Phi (ψ : MonotoneWeight) {s u : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hu : Real.log ((s ^ 2)⁻¹) ≤ u) :
    s ^ 2 * ψ u ≤ Phi ψ s := by
  rw [Phi_of_pos ψ hs0]
  exact mul_le_mul_of_nonneg_left (ψ.antitone (log_inv_sq_nonneg hs0 hs1) hu) (sq_nonneg s)

end R427
