import R263.Subordination
import R263.UpperBound
import R263.LowerBound

/-!
# R263: Main Theorem — The Critical Aperture for Poisson Maximal Functions

Combines the dimension-free upper bound (`R263/UpperBound.lean`), the exact shell
geometry and critical annulus lower bound (`R263/LowerBound.lean`), and the
subordination kernel estimates (`R263/Subordination.lean`) to formalize
Theorem 1.1 of Peng, Tang, and Zheng:

* For fixed `1 < p < ∞` and finite apertures `α_d ≥ 0`,
  `sup_d ‖N_{α_d}‖_{p→p} < ∞` if and only if `∃ M < √(p - 1), ∀ᶠ d, α_d ≤ M`
  (equivalently `limsup_{d → ∞} α_d < √(p - 1)`).
* Quantitative critical lower bound: for `T = min(√d, |p - 1 - α|⁻¹) ≥ T₀(p)`,
  `‖N_α‖_{p→p} ≥ c_p · T^{1/(2p)}`.
* At the critical aperture `α² = p - 1`, `‖N_α‖_{p→p} ≥ c_p · d^{1/(4p)}`.
* For fixed `α² > p - 1`, `‖N_α‖_{p→p} ≥ exp(c_{p,α} · d)` for large `d`.
-/

noncomputable section

open Real Filter Topology

namespace R263

/-- Bundled analytic inputs for Theorem 1.1 of R263, keeping all external
harmonic-analysis / Stein maximal-ergodic / radial-integration estimates as
explicit structure fields rather than global axioms. -/
structure R263Setup (p : ℝ) extends SubordinationUpperHyp p where
  hp : 1 < p
  /-- Monotonicity in aperture: `N_α f ≤ N_β f` when `α ≤ β`. -/
  mono_alpha : ∀ d {α β : ℝ}, 0 ≤ α → α ≤ β → normN d α ≤ normN d β
  /-- Critical-annulus lower bound threshold `T₀(p) ≥ 1`. -/
  T0 : ℝ
  hT0 : 1 ≤ T0
  /-- Critical-annulus constant `c_p > 0`. -/
  cp : ℝ
  hcp : 0 < cp
  /-- Quantitative lower bound from Section 4 of R263:
  whenever `T = criticalT d p α ≥ T₀(p)`, `‖N_α‖_{p→p} ≥ c_p · T^{1/(2p)}`. -/
  critical_lower_bound : ∀ (d : ℕ) (α : ℝ), 0 ≤ α →
    T0 ≤ criticalT d p α →
    cp * (criticalT d p α) ^ (1 / (2 * p)) ≤ normN d α
  /-- Exponential lower bound from Section 3 of R263:
  for fixed `α² > p - 1`, there exist `c > 0` and `d₀` such that
  `‖N_α‖_{p→p} ≥ exp(c · d)` for all `d ≥ d₀`. -/
  supercritical_exp_lower_bound : ∀ (α : ℝ), 0 ≤ α → p - 1 < α ^ 2 →
    ∃ (c : ℝ) (d₀ : ℕ), 0 < c ∧ ∀ d ≥ d₀, exp (c * d) ≤ normN d α
  /-- For each fixed dimension `d`, any finite aperture has finite norm
  (from the cone comparison inequality `cone_comparison_sq`). -/
  finite_dim_bound : ∀ (d : ℕ) (α : ℝ), 0 ≤ α → ∃ M : ℝ, normN d α ≤ M

/-- Quantitative lower bound at the critical aperture `α² = p - 1`:
`‖N_α‖_{p→p} ≥ c_p · d^{1/(4p)}` whenever `√d ≥ T₀(p)`. -/
theorem critical_aperture_lower_bound {p : ℝ} (S : R263Setup p)
    (d : ℕ) {α : ℝ} (hα : 0 ≤ α) (heq : α ^ 2 = p - 1)
    (hd : S.T0 ≤ √(d : ℝ)) :
    S.cp * (d : ℝ) ^ (1 / (4 * p)) ≤ S.normN d α := by
  have hp0 : 0 < p := lt_trans zero_lt_one S.hp
  have hT_eq : criticalT d p α = √(d : ℝ) := criticalT_at_eq d heq
  have h := S.critical_lower_bound d α hα (by rw [hT_eq]; exact hd)
  rw [hT_eq, critical_aperture_exponent hp0] at h
  exact h

/-- If a sequence of apertures `α_d ≥ 0` stays eventually below some `M < √(p - 1)`,
then `‖N_{α_d}‖_{p→p}` is uniformly bounded in `d`. -/
theorem uniform_bound_of_eventually_lt_critical {p : ℝ} (S : R263Setup p)
    (α : ℕ → ℝ) (hα_nn : ∀ d, 0 ≤ α d)
    {M : ℝ} (hM_lt : M < √(p - 1)) (h_ev : ∀ᶠ d in atTop, α d ≤ M) :
    BddAbove (Set.range fun d => S.normN d (α d)) := by
  have hp1 : 0 < p - 1 := by linarith [S.hp]
  have hM_nn : 0 ≤ M := by
    obtain ⟨d, hd⟩ := h_ev.exists
    linarith [hα_nn d]
  have hM_sq : M ^ 2 < p - 1 := by
    have := sq_sqrt hp1.le
    nlinarith
  obtain ⟨U, hU_pos, hU⟩ := dimension_free_upper_bound S.toSubordinationUpperHyp hM_sq
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N, hN⟩ := h_ev
  let B : ℝ := max U (Finset.sup' (Finset.range (N + 1)) (by simp) fun d => S.normN d (α d))
  refine ⟨B, ?_⟩
  rintro _ ⟨d, rfl⟩
  by_cases hd : N ≤ d
  · calc S.normN d (α d)
        ≤ S.normN d M := S.mono_alpha d (hα_nn d) (hN d hd)
      _ ≤ U := hU d
      _ ≤ B := le_max_left _ _
  · have hmem : d ∈ Finset.range (N + 1) := by
      simp only [Finset.mem_range]; omega
    exact (Finset.le_sup' (fun k => S.normN k (α k)) hmem).trans (le_max_right _ _)

/-- Converse direction: if `‖N_{α_d}‖_{p→p}` is uniformly bounded, then `α_d` cannot
approach or exceed `√(p - 1)` along any subsequence; hence there exists `M < √(p - 1)`
such that eventually `α_d ≤ M`. -/
theorem eventually_lt_critical_of_uniform_bound {p : ℝ} (S : R263Setup p)
    (α : ℕ → ℝ) (hα_nn : ∀ d, 0 ≤ α d)
    (hbdd : BddAbove (Set.range fun d => S.normN d (α d))) :
    ∃ M : ℝ, M < √(p - 1) ∧ ∀ᶠ d in atTop, α d ≤ M := by
  obtain ⟨B, hB⟩ := hbdd
  have hp0 : 0 < p := lt_trans zero_lt_one S.hp
  have hp1 : 0 < p - 1 := by linarith [S.hp]
  have hB_nn : 0 ≤ B := le_trans (S.normN_nonneg 0 (α 0)) (hB ⟨0, rfl⟩)
  -- Choose T₁ ≥ T₀(p) so large that c_p * T₁^(1/(2p)) > B
  let T₁ : ℝ := max S.T0 (((B + 1) / S.cp) ^ (2 * p))
  have hT₁_ge : S.T0 ≤ T₁ := le_max_left _ _
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le (by linarith [S.hT0]) hT₁_ge
  have hT₁_big : B < S.cp * T₁ ^ (1 / (2 * p)) := by
    have h1 : ((B + 1) / S.cp) ^ (2 * p) ≤ T₁ := le_max_right _ _
    have h2 : (B + 1) / S.cp ≤ T₁ ^ (1 / (2 * p)) := by
      have hpos : 0 ≤ (B + 1) / S.cp := div_nonneg (by linarith) S.hcp.le
      have hr := rpow_le_rpow (rpow_nonneg hpos _) h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * p))
      rw [← rpow_mul hpos, mul_one_div_cancel (by positivity : 2 * p ≠ 0), rpow_one] at hr
      exact hr
    have h3 : B + 1 ≤ S.cp * T₁ ^ (1 / (2 * p)) := by
      have := (div_le_iff₀ S.hcp).mp h2
      linarith
    linarith
  -- Choose δ₁ = 1 / T₁ > 0 and M = √(max(0, p - 1 - δ₁)) < √(p - 1)
  have h_gap : 0 < 1 / T₁ := by positivity
  -- Better: use M² = p - 1 - 1 / (2 * T₁) when 1 / (2 * T₁) < p - 1;
  -- in general just take any ε > 0 with ε < min(p - 1, 1 / T₁).
  let ε : ℝ := min ((p - 1) / 2) (1 / T₁)
  have hε_pos : 0 < ε := lt_min (by linarith) h_gap
  have hε_lt_p1 : ε < p - 1 := (min_le_left _ _).trans_lt (by linarith)
  have hε_le_inv : ε ≤ 1 / T₁ := min_le_right _ _
  let M : ℝ := √(p - 1 - ε)
  have hM_lt : M < √(p - 1) := sqrt_lt_sqrt (by linarith) (by linarith)
  refine ⟨M, hM_lt, ?_⟩
  -- For all d with T₁² ≤ d, we must have α d ≤ M
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (T₁ ^ 2), fun d hd => ?_⟩
  by_contra hgt
  push_neg at hgt
  have hM_nn : 0 ≤ M := sqrt_nonneg _
  have h_sq_gt : p - 1 - ε < (α d) ^ 2 := by
    have hMsq : M ^ 2 = p - 1 - ε := sq_sqrt (by linarith)
    nlinarith
  have hd_ge : T₁ ^ 2 ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have hsqrt_d : T₁ ≤ √(d : ℝ) := by
    calc T₁ = √(T₁ ^ 2) := (sqrt_sq hT₁_pos.le).symm
      _ ≤ √(d : ℝ) := sqrt_le_sqrt hd_ge
  by_cases h_crit : (α d) ^ 2 ≤ p - 1
  · -- In the subcritical/critical window: T = criticalT d p (α d) ≥ T₁
    have hT_ge : T₁ ≤ criticalT d p (α d) := by
      unfold criticalT
      split_ifs
      · exact hsqrt_d
      · refine le_min hsqrt_d ?_
        have hdiff_pos : 0 < p - 1 - (α d) ^ 2 := by
          by_contra hle; push_neg at hle
          have : (α d) ^ 2 = p - 1 := by linarith
          contradiction
        rw [abs_of_pos hdiff_pos]
        rw [le_inv_comm₀ hT₁_pos hdiff_pos]
        have : p - 1 - (α d) ^ 2 < ε := by linarith
        linarith [show ε ≤ T₁⁻¹ by simpa [one_div] using hε_le_inv]
    have h_low := S.critical_lower_bound d (α d) (hα_nn d) (hT₁_ge.trans hT_ge)
    have h_mono : S.cp * T₁ ^ (1 / (2 * p)) ≤ S.cp * (criticalT d p (α d)) ^ (1 / (2 * p)) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hT₁_pos.le hT_ge (by positivity)) S.hcp.le
    have h_up : S.normN d (α d) ≤ B := hB ⟨d, rfl⟩
    linarith
  · -- Above the threshold: by monotonicity, normN d (α d) ≥ normN d √(p - 1)
    push_neg at h_crit
    let α₀ : ℝ := √(p - 1)
    have hα₀_nn : 0 ≤ α₀ := sqrt_nonneg _
    have hα₀_le : α₀ ≤ α d := by
      have := sq_sqrt hp1.le
      nlinarith [hα_nn d]
    have hT_eq : criticalT d p α₀ = √(d : ℝ) := criticalT_at_eq d (sq_sqrt hp1.le)
    have h_low := S.critical_lower_bound d α₀ hα₀_nn (by rw [hT_eq]; exact hT₁_ge.trans hsqrt_d)
    rw [hT_eq] at h_low
    have h_mono : S.cp * T₁ ^ (1 / (2 * p)) ≤ S.cp * (√(d : ℝ)) ^ (1 / (2 * p)) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hT₁_pos.le hsqrt_d (by positivity)) S.hcp.le
    have h_mon_a : S.normN d α₀ ≤ S.normN d (α d) := S.mono_alpha d hα₀_nn hα₀_le
    have h_up : S.normN d (α d) ≤ B := hB ⟨d, rfl⟩
    linarith

/-- **Main Theorem of R263 (Theorem 1.1)**:
For fixed `1 < p < ∞` and finite apertures `α_d ≥ 0`,
`sup_d ‖N_{α_d}‖_{p→p} < ∞` if and only if `∃ M < √(p - 1), ∀ᶠ d, α_d ≤ M`
(equivalently `limsup_{d → ∞} α_d < √(p - 1)`). -/
theorem r263_main_theorem {p : ℝ} (S : R263Setup p)
    (α : ℕ → ℝ) (hα_nn : ∀ d, 0 ≤ α d) :
    BddAbove (Set.range fun d => S.normN d (α d)) ↔
      ∃ M : ℝ, M < √(p - 1) ∧ ∀ᶠ d in atTop, α d ≤ M :=
  ⟨eventually_lt_critical_of_uniform_bound S α hα_nn,
   fun ⟨_, hM, hev⟩ => uniform_bound_of_eventually_lt_critical S α hα_nn hM hev⟩

/-- Specialization to constant aperture `α`: `sup_d ‖N_α‖_{p→p} < ∞ ↔ α² < p - 1`. -/
theorem r263_fixed_aperture_iff {p α : ℝ} (S : R263Setup p) (hα : 0 ≤ α) :
    BddAbove (Set.range fun d => S.normN d α) ↔ α ^ 2 < p - 1 := by
  have hp1 : 0 < p - 1 := by linarith [S.hp]
  rw [r263_main_theorem S (fun _ => α) (fun _ => hα)]
  constructor
  · rintro ⟨M, hM, hev⟩
    obtain ⟨d, hd⟩ := hev.exists
    have hlt : α < √(p - 1) := lt_of_le_of_lt hd hM
    have hsq := sq_sqrt hp1.le
    nlinarith
  · intro hsq
    have hlt : α < √(p - 1) := by
      have := sq_sqrt hp1.le
      nlinarith [sqrt_nonneg (p - 1)]
    exact ⟨α, hlt, Filter.Eventually.of_forall fun _ => le_rfl⟩

end R263

end
