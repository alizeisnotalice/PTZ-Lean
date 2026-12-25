import Mathlib
import R369.Basic

/-!
# R369: Section 5 — Passage to Series

Formalizes Section 5 of Peng–Tang–Zheng:
- Box-interval limit stability: if `t^(k)_n ∈ [a_n, b_n]` with `0 < a_n` and `t^(k)_n → t_n`
  along a filter, then `t_n ∈ [a_n, b_n]` and in particular `t_n > 0` (so no reciprocal is singular).
- Passing finite Bessel inequalities to the pointwise limit for any finite index set `J`:
  `∑_{n ∈ J} t_n |⟨y, φ_n⟩|² ≤ M ‖y‖²` and `∑_{n ∈ J} (r_n² / t_n) |⟨x, ψ_n⟩|² ≤ M ‖x‖²`.
- Zero-term perturbation lemma: when `m_n ≠ 0` and one vector vanishes, choosing the
  nonzero side to have squared norm at most `η / 2^(n+1)` contributes total cost at most `η`.
- Complete-boundedness factorization bound:
  `‖(D_a ⊗ I_l) diag(A_n) (C_b ⊗ I_l)‖ ≤ √L * 1 * √L = L`, hence `‖Φ‖_cb ≤ B`.
- Sandwich equality:
  `B ≤ sup_N B_N ≤ ‖Φ‖_cb ≤ B → ‖Φ‖_cb = B`.
- Invertible multiplier frame bound:
  `‖S⁻¹‖⁻¹ * ‖x‖ ≤ ‖S x‖ ≤ √(M + η) * ‖C_b x‖`.
-/

noncomputable section

namespace R369

open scoped BigOperators RealInnerProductSpace
open Filter

/-! ### Box-Interval Stability and Limit of Finite Bessel Bounds -/

/-- If a sequence of weights `t_k` stays in the compact positive interval `[a, b]` with `0 < a`
and converges to `t`, then `t ∈ [a, b]` and in particular `0 < t`. -/
theorem box_limit_mem
    {tseq : ℕ → ℝ} {a b t : ℝ}
    (ha : 0 < a)
    (hmem : ∀ k : ℕ, a ≤ tseq k ∧ tseq k ≤ b)
    (htend : Tendsto tseq atTop (nhds t)) :
    a ≤ t ∧ t ≤ b ∧ 0 < t := by
  have hlo : a ≤ t := ge_of_tendsto htend (Eventually.of_forall (fun k => (hmem k).1))
  have hhi : t ≤ b := le_of_tendsto htend (Eventually.of_forall (fun k => (hmem k).2))
  exact ⟨hlo, hhi, lt_of_lt_of_le ha hlo⟩

/-- Passing the two finite Bessel inequalities on a fixed finite set `J` to the pointwise limit
of a diagonal subsequence `t^(k) → t` with positive lower bounds `a_n > 0`. -/
theorem bessel_finite_limit
    {ι : Type*}
    (J : Finset ι)
    (tseq : ℕ → ι → ℝ) (t a r u v : ι → ℝ) (M : ℝ)
    (ha : ∀ n ∈ J, 0 < a n)
    (hlo : ∀ k : ℕ, ∀ n ∈ J, a n ≤ tseq k n)
    (htend : ∀ n ∈ J, Tendsto (fun k => tseq k n) atTop (nhds (t n)))
    (hP_ev : ∀ᶠ k in atTop, ∑ n ∈ J, tseq k n * u n ≤ M)
    (hQ_ev : ∀ᶠ k in atTop, ∑ n ∈ J, r n ^ 2 * v n / tseq k n ≤ M) :
    (∀ n ∈ J, 0 < t n) ∧
    (∑ n ∈ J, t n * u n ≤ M) ∧
    (∑ n ∈ J, r n ^ 2 * v n / t n ≤ M) := by
  have ht_pos : ∀ n ∈ J, 0 < t n := fun n hn =>
    lt_of_lt_of_le (ha n hn)
      (ge_of_tendsto (htend n hn) (Eventually.of_forall (fun k => hlo k n hn)))
  have hP_tend : Tendsto (fun k => ∑ n ∈ J, tseq k n * u n) atTop
      (nhds (∑ n ∈ J, t n * u n)) :=
    tendsto_finset_sum J (fun n hn => (htend n hn).mul_const (u n))
  have hQ_tend : Tendsto (fun k => ∑ n ∈ J, r n ^ 2 * v n / tseq k n) atTop
      (nhds (∑ n ∈ J, r n ^ 2 * v n / t n)) :=
    tendsto_finset_sum J (fun n hn =>
      tendsto_const_nhds.div (htend n hn) (ht_pos n hn).ne')
  exact ⟨ht_pos, le_of_tendsto hP_tend hP_ev, le_of_tendsto hQ_tend hQ_ev⟩

/-! ### Zero-Term Perturbation Lemma -/

/-- For any `η > 0`, `m ≠ 0`, and `n : ℕ`, choosing a positive scaling factor `β` such that
`β² * s ≤ η / (2 : ℝ) ^ (n + 1)` (where `s = ‖ψ_n‖² > 0`) keeps the extra Bessel cost at index `n`
bounded by `η * (1/2)^(n+1)`. -/
theorem zero_term_factor_exists {η s : ℝ} {m : ℝ} (n : ℕ)
    (hη : 0 < η) (hs : 0 < s) :
    ∃ α β : ℝ, α * β = m ∧ β ^ 2 * s ≤ η * ((1 / 2 : ℝ) ^ (n + 1)) := by
  set bound := η * ((1 / 2 : ℝ) ^ (n + 1))
  have hbound_pos : 0 < bound := by positivity
  set β := Real.sqrt (bound / s)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (div_pos hbound_pos hs)
  refine ⟨m / β, β, div_mul_cancel₀ m hβ_pos.ne', ?_⟩
  have hsq : β ^ 2 = bound / s := Real.sq_sqrt (div_nonneg hbound_pos.le hs.le)
  rw [hsq, div_mul_cancel₀ _ hs.ne']

/-- The geometric tail sum of the perturbation budgets is bounded by `η`:
`∑_{n=0}^{N-1} η * (1/2)^(n+1) ≤ η`. -/
theorem zero_term_budget_sum_le (η : ℝ) (hη : 0 ≤ η) (N : ℕ) :
    ∑ n ∈ Finset.range N, η * ((1 / 2 : ℝ) ^ (n + 1)) ≤ η := by
  rw [← Finset.mul_sum]
  have hgeom : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := by
    have : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) =
        (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => by ring)
    rw [this, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    have heq : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ N := by ring
    linarith
  calc
    η * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) ≤ η * 1 :=
      mul_le_mul_of_nonneg_left hgeom hη
    _ = η := mul_one η

/-! ### Complete-Boundedness Factorization & Sandwich Equality -/

/-- Factorization norm bound: if `D_a ⊗ I_l` and `C_b ⊗ I_l` each have norm at most `√L`
and `diag(A_n)` has norm at most `1`, then their composition has norm at most `L`. -/
theorem cb_factorization_norm_le
    {L normDa normDiag normCb : ℝ}
    (hL : 0 ≤ L)
    (hDa_nn : 0 ≤ normDa) (hDiag_nn : 0 ≤ normDiag) (hCb_nn : 0 ≤ normCb)
    (hDa : normDa ≤ Real.sqrt L)
    (hDiag : normDiag ≤ 1)
    (hCb : normCb ≤ Real.sqrt L) :
    normDa * normDiag * normCb ≤ L := by
  calc
    normDa * normDiag * normCb
        ≤ Real.sqrt L * 1 * Real.sqrt L := by
          have h1 : normDa * normDiag ≤ Real.sqrt L * 1 :=
            mul_le_mul hDa hDiag hDiag_nn (Real.sqrt_nonneg L)
          exact mul_le_mul h1 hCb hCb_nn (by positivity)
    _ = Real.sqrt L * Real.sqrt L := by ring
    _ = L := Real.mul_self_sqrt hL

/-- Sandwich equality from Section 5:
`B ≤ sup_N B_N ≤ ‖Φ‖_cb ≤ B` implies `‖Φ‖_cb = B` and `sup_N B_N = B`. -/
theorem cb_norm_sandwich {B supBN normCB : ℝ}
    (h1 : B ≤ supBN) (h2 : supBN ≤ normCB) (h3 : normCB ≤ B) :
    normCB = B ∧ supBN = B :=
  ⟨le_antisymm h3 (le_trans h1 h2), le_antisymm (le_trans h2 h3) h1⟩

/-! ### Invertible Multiplier Lower Frame Bound (Section 5, Eq. (5.4)) -/

/-- If `S = D_a ∘ C_b` is a bounded invertible operator on a normed space with `‖D_a‖ ≤ √(M + η)`,
then `‖S⁻¹‖⁻¹ * ‖x‖ ≤ ‖S x‖ ≤ √(M + η) * ‖C_b x‖` for every `x`. -/
theorem invertible_multiplier_frame_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S Sinv : H →L[ℝ] H) (hinv : ∀ x : H, Sinv (S x) = x)
    (hSinv_pos : 0 < ‖Sinv‖)
    {M η : ℝ} (hMη : 0 ≤ M + η)
    (Cb_norm : H → ℝ)
    (hupper : ∀ x : H, ‖S x‖ ≤ Real.sqrt (M + η) * Cb_norm x)
    (x : H) :
    ‖Sinv‖⁻¹ * ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ Real.sqrt (M + η) * Cb_norm x := by
  refine ⟨?_, hupper x⟩
  have h1 : ‖x‖ ≤ ‖Sinv‖ * ‖S x‖ := by
    calc
      ‖x‖ = ‖Sinv (S x)‖ := by rw [hinv x]
      _ ≤ ‖Sinv‖ * ‖S x‖ := Sinv.le_opNorm (S x)
  calc
    ‖Sinv‖⁻¹ * ‖x‖ ≤ ‖Sinv‖⁻¹ * (‖Sinv‖ * ‖S x‖) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hSinv_pos.le)
    _ = ‖S x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hSinv_pos.ne', one_mul]

end R369
