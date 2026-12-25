import R263.CriticalLowerActual
import R263.SupercriticalActual
namespace R263
open Real Filter Topology Set MeasureTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def realPoissonNorm (d:ℕ) (p α:ℝ):ℝ := (poissonNorm d p α).toReal
lemma realPoissonNorm_nonneg (d:ℕ) (p α:ℝ):0≤realPoissonNorm d p α := ENNReal.toReal_nonneg
lemma realPoissonNorm_mono {p:ℝ} (hp:1<p) (d:ℕ) {α β:ℝ} (hα:0≤α) (hab:α≤β):
    realPoissonNorm d p α≤realPoissonNorm d p β :=
  ENNReal.toReal_mono (finite_dim_bound_actual d hp (hα.trans hab)) (poissonNorm_mono (by linarith) hab)
lemma criticalT0_ge_one (p:ℝ):1≤criticalT0 p := (by norm_num: (1:ℝ)≤4).trans (le_max_left _ _)
lemma real_critical_lower {p:ℝ} (hp:1<p) (d:ℕ) (α:ℝ) (hα:0≤α)
    (hT:criticalT0 p≤criticalT d p α):
    criticalC p*(criticalT d p α)^(1/(2*p))≤realPoissonNorm d p α := by
  have h:=ENNReal.toReal_mono (finite_dim_bound_actual d hp hα) (critical_lower_actual d hp hα hT)
  rw [ENNReal.toReal_ofReal (mul_nonneg (criticalC_pos hp).le (Real.rpow_nonneg (by linarith [criticalT0_ge_one p]:0≤criticalT d p α) _))] at h
  exact h

/-- Quantitative lower bound at the critical aperture `α² = p - 1`:
`‖N_α‖_{p→p} ≥ c_p · d^{1/(4p)}` whenever `√d ≥ T₀(p)`. -/
theorem actual_critical_aperture_bound {p : ℝ} (hp : 1 < p)
    (d : ℕ) {α : ℝ} (hα : 0 ≤ α) (heq : α ^ 2 = p - 1)
    (hd : criticalT0 p ≤ √(d : ℝ)) :
    criticalC p * (d : ℝ) ^ (1 / (4 * p)) ≤ realPoissonNorm d p α := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hT_eq : criticalT d p α = √(d : ℝ) := criticalT_at_eq d heq
  have h := real_critical_lower hp d α hα (by rw [hT_eq]; exact hd)
  rw [hT_eq, critical_aperture_exponent hp0] at h
  exact h

/-- If a sequence of apertures `α_d ≥ 0` stays eventually below some `M < √(p - 1)`,
then `‖N_{α_d}‖_{p→p}` is uniformly bounded in `d`. -/
theorem actual_uniform_bound_of_eventually_lt {p : ℝ} (hp : 1 < p)
    (α : ℕ → ℝ) (hα_nn : ∀ d, 0 ≤ α d)
    {M : ℝ} (hM_lt : M < √(p - 1)) (h_ev : ∀ᶠ d in atTop, α d ≤ M) :
    BddAbove (Set.range fun d => realPoissonNorm d p (α d)) := by
  have hp1 : 0 < p - 1 := by linarith [hp]
  have hM_nn : 0 ≤ M := by
    obtain ⟨d, hd⟩ := h_ev.exists
    linarith [hα_nn d]
  have hM_sq : M ^ 2 < p - 1 := by
    have := sq_sqrt hp1.le
    nlinarith
  obtain ⟨C, hCfin, hC⟩ := actual_subcritical_uniform hp hM_sq
  let U:=C.toReal
  have hU (d:ℕ):realPoissonNorm d p M ≤ U:=ENNReal.toReal_mono hCfin (hC d)
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N, hN⟩ := h_ev
  let B : ℝ := max U (Finset.sup' (Finset.range (N + 1)) (by simp) fun d => realPoissonNorm d p (α d))
  refine ⟨B, ?_⟩
  rintro _ ⟨d, rfl⟩
  by_cases hd : N ≤ d
  · calc realPoissonNorm d p (α d)
        ≤ realPoissonNorm d p M := realPoissonNorm_mono hp d (hα_nn d) (hN d hd)
      _ ≤ U := hU d
      _ ≤ B := le_max_left _ _
  · have hmem : d ∈ Finset.range (N + 1) := by
      simp only [Finset.mem_range]; omega
    exact (Finset.le_sup' (fun k => realPoissonNorm k p (α k)) hmem).trans (le_max_right _ _)

/-- Converse direction: if `‖N_{α_d}‖_{p→p}` is uniformly bounded, then `α_d` cannot
approach or exceed `√(p - 1)` along any subsequence; hence there exists `M < √(p - 1)`
such that eventually `α_d ≤ M`. -/
theorem actual_eventually_lt_of_uniform {p : ℝ} (hp : 1 < p)
    (α : ℕ → ℝ) (hα_nn : ∀ d, 0 ≤ α d)
    (hbdd : BddAbove (Set.range fun d => realPoissonNorm d p (α d))) :
    ∃ M : ℝ, M < √(p - 1) ∧ ∀ᶠ d in atTop, α d ≤ M := by
  obtain ⟨B, hB⟩ := hbdd
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := by linarith [hp]
  have hB_nn : 0 ≤ B := le_trans (realPoissonNorm_nonneg 0 p (α 0)) (hB ⟨0, rfl⟩)
  -- Choose T₁ ≥ T₀(p) so large that c_p * T₁^(1/(2p)) > B
  let T₁ : ℝ := max (criticalT0 p) (((B + 1) / criticalC p) ^ (2 * p))
  have hT₁_ge : criticalT0 p ≤ T₁ := le_max_left _ _
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le (by linarith [criticalT0_ge_one p]) hT₁_ge
  have hT₁_big : B < criticalC p * T₁ ^ (1 / (2 * p)) := by
    have h1 : ((B + 1) / criticalC p) ^ (2 * p) ≤ T₁ := le_max_right _ _
    have h2 : (B + 1) / criticalC p ≤ T₁ ^ (1 / (2 * p)) := by
      have hpos : 0 ≤ (B + 1) / criticalC p := div_nonneg (by linarith) (criticalC_pos hp).le
      have hr := rpow_le_rpow (rpow_nonneg hpos _) h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * p))
      rw [← rpow_mul hpos, mul_one_div_cancel (by positivity : 2 * p ≠ 0), rpow_one] at hr
      exact hr
    have h3 : B + 1 ≤ criticalC p * T₁ ^ (1 / (2 * p)) := by
      have := (div_le_iff₀ (criticalC_pos hp)).mp h2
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
    have h_low := real_critical_lower hp d (α d) (hα_nn d) (hT₁_ge.trans hT_ge)
    have h_mono : criticalC p * T₁ ^ (1 / (2 * p)) ≤ criticalC p * (criticalT d p (α d)) ^ (1 / (2 * p)) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hT₁_pos.le hT_ge (by positivity)) (criticalC_pos hp).le
    have h_up : realPoissonNorm d p (α d) ≤ B := hB ⟨d, rfl⟩
    linarith
  · -- Above the threshold: by monotonicity, normN d (α d) ≥ normN d √(p - 1)
    push_neg at h_crit
    let α₀ : ℝ := √(p - 1)
    have hα₀_nn : 0 ≤ α₀ := sqrt_nonneg _
    have hα₀_le : α₀ ≤ α d := by
      have := sq_sqrt hp1.le
      nlinarith [hα_nn d]
    have hT_eq : criticalT d p α₀ = √(d : ℝ) := criticalT_at_eq d (sq_sqrt hp1.le)
    have h_low := real_critical_lower hp d α₀ hα₀_nn (by rw [hT_eq]; exact hT₁_ge.trans hsqrt_d)
    rw [hT_eq] at h_low
    have h_mono : criticalC p * T₁ ^ (1 / (2 * p)) ≤ criticalC p * (√(d : ℝ)) ^ (1 / (2 * p)) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hT₁_pos.le hsqrt_d (by positivity)) (criticalC_pos hp).le
    have h_mon_a : realPoissonNorm d p α₀ ≤ realPoissonNorm d p (α d) := realPoissonNorm_mono hp d hα₀_nn hα₀_le
    have h_up : realPoissonNorm d p (α d) ≤ B := hB ⟨d, rfl⟩
    linarith

/-- **Main Theorem of R263 (Theorem 1.1)**:
For fixed `1 < p < ∞` and finite apertures `α_d ≥ 0`,
`sup_d ‖N_{α_d}‖_{p→p} < ∞` if and only if `∃ M < √(p - 1), ∀ᶠ d, α_d ≤ M`
(equivalently `limsup_{d → ∞} α_d < √(p - 1)`). -/
theorem paper_main_eventual {p : ℝ} (hp : 1 < p)
    (α : ℕ → ℝ) (hα_nn : ∀ d, 0 ≤ α d) :
    BddAbove (Set.range fun d => realPoissonNorm d p (α d)) ↔
      ∃ M : ℝ, M < √(p - 1) ∧ ∀ᶠ d in atTop, α d ≤ M :=
  ⟨actual_eventually_lt_of_uniform hp α hα_nn,
   fun ⟨_, hM, hev⟩ => actual_uniform_bound_of_eventually_lt hp α hα_nn hM hev⟩

/-- Specialization to constant aperture `α`: `sup_d ‖N_α‖_{p→p} < ∞ ↔ α² < p - 1`. -/
theorem actual_fixed_aperture_iff {p α : ℝ} (hp : 1 < p) (hα : 0 ≤ α) :
    BddAbove (Set.range fun d => realPoissonNorm d p α) ↔ α ^ 2 < p - 1 := by
  have hp1 : 0 < p - 1 := by linarith [hp]
  rw [paper_main_eventual hp (fun _ => α) (fun _ => hα)]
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


end
end R263
