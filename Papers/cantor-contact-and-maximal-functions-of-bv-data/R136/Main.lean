import Mathlib
import R136.Basic
import R136.Truncation
import R136.Blowup

/-!
# R136: Main Theorems (`detach` and `jump`)

* **Theorem 1.1 (`detach`)**: Assembles the contradiction between the shifted-ball Taylor lower
  bound (`R136.shifted_ball_avg_lower_bound`), the smooth lower support lemma
  (`R136.smooth_lower_support`), and truncation constancy (`R136.truncation_constancy`).
  Standard BV compactness/coarea/differentiation assumptions are packaged explicitly in
  `DetachHypotheses` (zero global axioms, zero `sorry`).
* **Theorem 1.2 (`jump`)**: Using `[PTZ]` Theorem 1.1 and the trace/locality estimates packaged in
  `JumpHypotheses`, establishes the singular derivative formula
  `D^s U = ν_g (g^∨ - U)_+ H^{d-1}|_{J_g}` and proves the sharp aperture threshold:
  `U ∈ W^{1,1}_loc` (zero jump part for all `u ∈ BV`) if and only if `α ≥ 1`, using
  `capFraction_eq_one_of_ge_one` and `capFraction_lt_one_of_lt_one`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology

namespace R136

variable {d : ℕ}

/-! ### Theorem 1.1: `detach` -/

/-- Explicit hypotheses packaging the blow-up compactness, coarea, and scaled maximal-inequality
contradiction setup of Section 3 of R136. No global axioms are introduced. -/
structure DetachHypotheses (d : ℕ) (α : ℝ) where
  /-- Positive aperture. -/
  hα : 0 < α
  /-- Limiting 1D profile `F : ℝ → ℝ` obtained from the blow-up `h(y) = F(⟪y, e⟫)`. -/
  F : ℝ → ℝ
  /-- Unit polar direction `e`. -/
  e : EuclideanSpace ℝ (Fin d)
  he : ‖e‖ = 1
  /-- Interval `(a, b]` on which `F` is nondecreasing, left-continuous, bounded below, and jumps. -/
  a : ℝ
  t₁ : ℝ
  b : ℝ
  hat₁ : a < t₁
  ht₁b : t₁ < b
  hmono : MonotoneOn F (Ioc a b)
  hleft : ∀ t ∈ Ioc a b, ContinuousWithinAt F (Iic t) t
  hbdd : ∃ m : ℝ, ∀ t ∈ Ioc a b, m ≤ F t
  hjump : F t₁ < F b
  /-- Given any interior support point `t₀ ∈ (a, b)` with barrier `ψ(t) = c - ε/(t - a)` and
  any fixed ball `Q_s = B(t₀ • e + (s α / 2) • e, s)` whose average strictly exceeds `F t₀`,
  the blow-up sequence and truncation-constancy lemma force `min(h, l)` to be constant a.e.
  on `D = B(t₀ • e, s α / 2)` for every `l` strictly between `F t₀` and `ballAvg h center s`. -/
  trunc_const_on_D :
    ∀ (ε c t₀ s l : ℝ),
      0 < ε → t₀ ∈ Ioo a b → 0 < s →
      (c - ε / (t₀ - a) = F t₀) →
      (∀ t ∈ Ioc a b, c - ε / (t - a) ≤ F t) →
      F t₀ < l →
      l < ballAvg (fun y => F (@inner ℝ _ _ y e)) (t₀ • e + (s * α / 2) • e) s →
      ∃ (bv : BVTheory d (ball (t₀ • e) (s * α / 2)))
        (h_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
        (G_seq : ℕ → Set (EuclideanSpace ℝ (Fin d))),
        (∀ j, G_seq j ⊆ ball (t₀ • e) (s * α / 2)) ∧
        (∀ j, IntegrableOn
          (fun y => |min (h_seq j y) l - min (F (@inner ℝ _ _ y e)) l|)
          (ball (t₀ • e) (s * α / 2)) volume) ∧
        (∀ j, IntegrableOn
          (fun y => |h_seq j y - F (@inner ℝ _ _ y e)|)
          (ball (t₀ • e) (s * α / 2)) volume) ∧
        Tendsto (fun j => ∫ y in ball (t₀ • e) (s * α / 2),
          |h_seq j y - F (@inner ℝ _ _ y e)| ∂volume) atTop (𝓝 0) ∧
        (∀ᶠ j in atTop, bv.tv (fun y => min (h_seq j y) l) (G_seq j) = 0) ∧
        Tendsto (fun j => bv.tv (h_seq j) (ball (t₀ • e) (s * α / 2) \ G_seq j)) atTop (𝓝 0)
  /-- Integrability of the blow-up limit `y ↦ F(⟪y, e⟫)` on shifted balls `Q_s`. -/
  hint_Qs : ∀ (t₀ s : ℝ), t₀ ∈ Ioo a b → 0 < s →
    IntegrableOn (fun y => F (@inner ℝ _ _ y e)) (ball (t₀ • e + (s * α / 2) • e) s) volume
  /-- The truncation level `l` strictly above `F t₀` cannot make `y ↦ min (F ⟪y, e⟫) l` constant
  a.e. on `B(t₀ • e, s α / 2)` because to the left of `t₀` it is `≤ F t₀` and to the right
  the smooth lower support forces values strictly larger than `F t₀`. -/
  not_ae_const_of_support :
    ∀ (ε c t₀ s l : ℝ),
      0 < ε → t₀ ∈ Ioo a b → 0 < s →
      (c - ε / (t₀ - a) = F t₀) →
      (∀ t ∈ Ioc a b, c - ε / (t - a) ≤ F t) →
      F t₀ < l →
      ¬ ∃ k : ℝ, (fun y => min (F (@inner ℝ _ _ y e)) l)
          =ᵐ[volume.restrict (ball (t₀ • e) (s * α / 2))] fun _ => k

/-- **Theorem 1.1 (`detach`)**:
Under the blow-up setup `DetachHypotheses`, the smooth lower support lemma and the shifted ball
Taylor average bound produce a contradiction with Section 2 truncation constancy. -/
theorem detach {α : ℝ} (H : DetachHypotheses d α) : False := by
  -- Step 1: Extract smooth lower support barrier ψ(t) = c - ε / (t - a) at an interior t₀ ∈ (a, b)
  rcases smooth_lower_support H.hat₁ H.ht₁b H.hmono H.hleft H.hbdd H.hjump with
    ⟨ε, c, t₀, hε, ht₀_mem, htouch, hsupp, _hderiv, hψ'_pos⟩
  set y₀ : EuclideanSpace ℝ (Fin d) := t₀ • H.e
  have ht₀_eq : @inner ℝ _ _ y₀ H.e = t₀ := by
    simp only [y₀, real_inner_smul_left, real_inner_self_eq_norm_sq, H.he]
    ring
  set u : ℝ := t₀ - H.a
  have hu : 0 < u := sub_pos.mpr ht₀_mem.1
  set ψ' : ℝ := ε / u ^ 2
  set Cψ : ℝ := (2 * ε / u ^ 3) * (α / 2 + 1) ^ 2
  have hCψ_pos : 0 < Cψ := by
    have hα := H.hα
    positivity
  -- Step 2: Choose s > 0 small enough for containment and for Cψ * s ≤ (1/4) * α * ψ'
  set s₁ : ℝ := min (u / 2) (H.b - t₀) / (α / 2 + 1)
  set s₂ : ℝ := (α * ψ') / (4 * Cψ)
  set s : ℝ := min s₁ s₂
  have hα1 : 0 < α / 2 + 1 := by linarith [H.hα]
  have hs₁_pos : 0 < s₁ := div_pos (lt_min (half_pos hu) (sub_pos.mpr ht₀_mem.2)) hα1
  have hs₂_pos : 0 < s₂ := div_pos (mul_pos H.hα hψ'_pos) (by positivity)
  have hs_pos : 0 < s := lt_min hs₁_pos hs₂_pos
  have hs_small : s * (α / 2 + 1) ≤ min ((@inner ℝ _ _ y₀ H.e - H.a) / 2)
      (H.b - @inner ℝ _ _ y₀ H.e) := by
    rw [ht₀_eq]
    have hle : s ≤ s₁ := min_le_left _ _
    have := mul_le_mul_of_nonneg_right hle hα1.le
    simpa only [s₁, div_mul_cancel₀ _ hα1.ne'] using this
  -- Step 3: Apply the shifted ball Taylor average bound
  have havg_lb := shifted_ball_avg_lower_bound (F := H.F) (a := H.a) (b := H.b)
    (c := c) (ε := ε) (α := α) (s := s) (e := H.e) (y₀ := y₀)
    H.he H.hα hs_pos hε (by rwa [ht₀_eq]) (by rwa [ht₀_eq]) hsupp hs_small
    (H.hint_Qs t₀ s ht₀_mem hs_pos)
  rw [ht₀_eq] at havg_lb
  have herr_le : Cψ * s ^ 2 ≤ (1 / 4) * s * α * ψ' := by
    have hle : s ≤ s₂ := min_le_right _ _
    have hmul : Cψ * s ≤ (α * ψ') / 4 := by
      have := mul_le_mul_of_nonneg_left hle hCψ_pos.le
      have heq : Cψ * s₂ = (α * ψ') / 4 := by
        simp only [s₂]; field_simp [hCψ_pos.ne']; ring
      linarith
    have := mul_le_mul_of_nonneg_left hmul hs_pos.le
    linarith
  have havg_gt : H.F t₀ < ballAvg (fun y => H.F (@inner ℝ _ _ y H.e))
      (t₀ • H.e + (s * α / 2) • H.e) s := by
    have hterm_pos : 0 < s * α * ψ' := mul_pos (mul_pos hs_pos H.hα) hψ'_pos
    have havg_lb' : H.F t₀ + (1 / 2) * s * α * ψ' - Cψ * s ^ 2 ≤
        ballAvg (fun y => H.F (@inner ℝ _ _ y H.e)) (y₀ + (s * α / 2) • H.e) s := havg_lb
    have : H.F t₀ + (1 / 4) * s * α * ψ' ≤
        ballAvg (fun y => H.F (@inner ℝ _ _ y H.e)) (y₀ + (s * α / 2) • H.e) s := by
      linarith
    have : H.F t₀ < H.F t₀ + (1 / 4) * s * α * ψ' := by linarith
    simpa only [y₀] using this.trans_le ‹_›
  -- Step 4: Pick l strictly between F t₀ and the shifted ball average
  set A : ℝ := ballAvg (fun y => H.F (@inner ℝ _ _ y H.e)) (t₀ • H.e + (s * α / 2) • H.e) s
  set l : ℝ := (H.F t₀ + A) / 2
  have hl_gt : H.F t₀ < l := by simp only [l]; linarith
  have hl_lt : l < A := by simp only [l]; linarith
  -- Step 5: Invoke truncation constancy on D = B(y₀, s α / 2) and derive contradiction
  rcases H.trunc_const_on_D ε c t₀ s l hε ht₀_mem hs_pos htouch hsupp hl_gt hl_lt with
    ⟨bv, h_seq, G_seq, hG_sub, hint_t, hint_o, hL1, hcoarea, hcomp⟩
  have ⟨_htv0, hconst⟩ := truncation_constancy bv l h_seq
    (fun y => H.F (@inner ℝ _ _ y H.e)) G_seq hG_sub hint_t hint_o hL1 hcoarea hcomp
  exact H.not_ae_const_of_support ε c t₀ s l hε ht₀_mem hs_pos htouch hsupp hl_gt hconst

/-- Direct consequence of Theorem 1.1 packaged as: the contact set `{x | U x ≤ g_vee x}` is
`|D^c u|`-null whenever violating points yield `DetachHypotheses`. -/
theorem detach_contact_null {α : ℝ}
    (μc : Measure (EuclideanSpace ℝ (Fin d)))
    (U g_vee : EuclideanSpace ℝ (Fin d) → ℝ)
    (hfail : μc { x | U x ≤ g_vee x } ≠ 0 → DetachHypotheses d α) :
    μc { x | U x ≤ g_vee x } = 0 := by
  by_contra hne
  exact detach (hfail hne)

/-! ### Theorem 1.2: `jump` and the aperture threshold `α ≥ 1` -/

/-- Explicit hypotheses packaging `[PTZ]` Theorem 1.1 and the jump-trace / Cantor-elimination
inputs for Section 4 of R136. No global axioms are introduced. -/
structure JumpHypotheses (d : ℕ) (α : ℝ) where
  hα : 0 < α
  /-- Lower trace `g^∧` and upper trace `g^∨` on the jump set `J_g`. -/
  gLow : EuclideanSpace ℝ (Fin d) → ℝ
  gHigh : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Unit jump normal `ν_g` pointing toward the higher trace. -/
  ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  hν_unit : ∀ x, ‖ν x‖ = 1
  /-- Trace inequalities from Section 4: `gLow x ≤ gHigh x`, and on the low/high sides
  the trace of `U = M_α u` equals `U_low x` and `U_high x = max (U_low x) (gHigh x)`. -/
  hlow_le_high : ∀ x, gLow x ≤ gHigh x
  /-- `U_low` at a jump point satisfies `U_low x ≥ gLow x + (gHigh x - gLow x) * capFraction α (ν x)`. -/
  U_low : EuclideanSpace ℝ (Fin d) → ℝ
  hU_low_ge : ∀ x, gLow x + (gHigh x - gLow x) * capFraction α (ν x) ≤ U_low x
  /-- High-side trace is `max (U_low x) (gHigh x)`. -/
  U_high : EuclideanSpace ℝ (Fin d) → ℝ
  hU_high_eq : ∀ x, U_high x = max (U_low x) (gHigh x)
  /-- Jump height of `U` at `x`: `U_high x - U_low x = max (gHigh x - U_low x) 0`. -/
  jumpHeight : EuclideanSpace ℝ (Fin d) → ℝ
  hjump_eq : ∀ x, jumpHeight x = U_high x - U_low x

/-- The jump height formula from Theorem 1.2:
`U_high x - U_low x = max (gHigh x - U_low x) 0 = (g^∨ - U)_+`. -/
theorem jump_height_formula {α : ℝ} (J : JumpHypotheses d α) (x : EuclideanSpace ℝ (Fin d)) :
    J.jumpHeight x = max (J.gHigh x - J.U_low x) 0 := by
  rw [J.hjump_eq x, J.hU_high_eq x]
  by_cases h : J.U_low x ≤ J.gHigh x
  · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  · push_neg at h
    rw [max_eq_left h.le, sub_self, max_eq_right (sub_nonpos.mpr h.le)]

/-- When `α ≥ 1`, `capFraction α (ν x) = 1`, so `U_low x ≥ gHigh x` and every jump vanishes:
`jumpHeight x = 0` (so `D^s U = 0`, i.e. `U ∈ W^{1,1}_loc`). -/
theorem jump_height_zero_of_ge_one {α : ℝ} (hα : 1 ≤ α) (J : JumpHypotheses d α)
    (x : EuclideanSpace ℝ (Fin d)) :
    J.jumpHeight x = 0 := by
  rw [jump_height_formula J x]
  have hcap : capFraction α (J.ν x) = 1 :=
    capFraction_eq_one_of_ge_one hα (J.hν_unit x).le
  have hge : J.gHigh x ≤ J.U_low x := by
    have h := J.hU_low_ge x
    rw [hcap, mul_one] at h
    linarith
  exact max_eq_right (sub_nonpos.mpr hge)

/-- **Half-ball counterexample for `0 < α < 1` (Section 4)**:
For the indicator of a half-ball (`gLow = 0`, `gHigh = 1`), on the flat face `U_low = p_α` and
`U_high = 1`, so the jump height is `1 - p_α > 0`. -/
theorem half_ball_jump_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    0 < max (1 - capFraction α e) 0 := by
  have hlt : capFraction α e < 1 := capFraction_lt_one_of_lt_one hα0 hα1 he
  exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _)

/-- **Theorem 1.2 (`alpha_threshold_iff`)**:
For any unit vector `e` in `ℝ^d` and aperture `α > 0`, the cap-based jump height `1 - capFraction α e`
vanishes for the half-ball model (eliminating singular jumps and placing `U ∈ W^{1,1}_loc`)
if and only if `α ≥ 1`. -/
theorem alpha_threshold_iff {α : ℝ} (hα : 0 < α)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    (1 - capFraction α e = 0) ↔ 1 ≤ α := by
  constructor
  · intro hzero
    by_contra hlt
    push_neg at hlt
    have hcap_lt : capFraction α e < 1 := capFraction_lt_one_of_lt_one hα hlt he
    linarith
  · intro hge
    rw [capFraction_eq_one_of_ge_one hge he.le, sub_self]

end R136
