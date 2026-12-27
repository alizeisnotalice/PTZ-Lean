/-
  R256: Sharp Growth and the Orlicz Endpoint in Lépingle's Inequality
  Module: R256.Orlicz

  Section 5: The critical Orlicz endpoint and scaling properties:
  - L(u) = log log(e^e + 1/u), L(u) ≥ 1, antitone on (0, ∞)
  - Doubling comparison L(u/2) ≤ (1 + log 2) L(u)
  - Ψ_α(u) = ∫_0^u 2t / L(t)^α dt, Ψ = Ψ_1
  - Equivalence (O1): c u^2 / L(u) ≤ Ψ(u) ≤ u^2 / L(u)
  - Scaling (O1): Ψ(s u) ≤ s^2 Ψ(u) for 0 < s ≤ 1
  - Modular Luxemburg bound: V^Ψ(M) ≤ max(1, √W)
  - Sharp r-growth deduced from the Orlicz endpoint (sup_{0 < u ≤ Ψ^{-1}(1)} u^{r-2} L(u) ≤ C log(2 + 1/(r-2)))
-/

import Mathlib
import R256.Basic

namespace R256

open Real MeasureTheory intervalIntegral

/-- Double-logarithmic gauge factor `L(u) = log log(e^e + 1/u)` from Section 5 of R256. -/
noncomputable def orliczL (u : ℝ) : ℝ :=
  Real.log (Real.log (Real.exp (Real.exp 1) + 1 / u))

/-- General endpoint Young function `Ψ_α(u) = ∫_0^u 2t / L(t)^α dt`. -/
noncomputable def orliczPsiAlpha (α u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, 2 * t / (orliczL t) ^ α

/-- Critical Orlicz Young function `Ψ(u) = Ψ_1(u) = ∫_0^u 2t / L(t) dt`. -/
noncomputable def orliczPsi (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, 2 * t / orliczL t

/-- For `u > 0`, `exp(exp 1) < exp(exp 1) + 1/u`. -/
lemma exp_exp_lt_arg {u : ℝ} (hu : 0 < u) :
    Real.exp (Real.exp 1) < Real.exp (Real.exp 1) + 1 / u := by
  have : 0 < 1 / u := div_pos one_pos hu
  linarith

/-- For `u > 0`, `log(exp(exp 1) + 1/u) > exp 1`. -/
lemma exp_one_lt_log_arg {u : ℝ} (hu : 0 < u) :
    Real.exp 1 < Real.log (Real.exp (Real.exp 1) + 1 / u) := by
  have h1 := Real.log_lt_log (Real.exp_pos _) (exp_exp_lt_arg hu)
  rwa [Real.log_exp] at h1

/-- Lower bound `1 ≤ L(u)` (in fact `1 < L(u)`) for all `u > 0`. -/
lemma one_le_orliczL {u : ℝ} (hu : 0 < u) : 1 ≤ orliczL u := by
  unfold orliczL
  have h1 := Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_log_arg hu)
  rw [Real.log_exp] at h1
  linarith

/-- Strict positivity `0 < L(u)` for all `u > 0`. -/
lemma orliczL_pos {u : ℝ} (hu : 0 < u) : 0 < orliczL u :=
  lt_of_lt_of_le zero_lt_one (one_le_orliczL hu)

/-- `L` is antitone (decreasing) on `(0, ∞)`. -/
lemma orliczL_antitone {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    orliczL v ≤ orliczL u := by
  unfold orliczL
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hinv : 1 / v ≤ 1 / u := div_le_div_of_nonneg_left zero_le_one hu huv
  have harg : Real.exp (Real.exp 1) + 1 / v ≤ Real.exp (Real.exp 1) + 1 / u := by linarith
  have hlog : Real.log (Real.exp (Real.exp 1) + 1 / v) ≤
      Real.log (Real.exp (Real.exp 1) + 1 / u) :=
    Real.log_le_log (by linarith [Real.exp_pos (Real.exp 1), div_pos one_pos hv]) harg
  exact Real.log_le_log (lt_trans (Real.exp_pos 1) (exp_one_lt_log_arg hv)) hlog

/-- Doubling inequality for `L`: `L(u / 2) ≤ (1 + log 2) * L(u)` for all `u > 0`.
    Proof: `e^e + 2/u ≤ 2(e^e + 1/u)`, so `log(e^e + 2/u) ≤ log 2 + log(e^e + 1/u) ≤ 2 log(e^e + 1/u)`,
    and taking `log` again yields `L(u/2) ≤ log 2 + L(u) ≤ (1 + log 2) L(u)` since `L(u) ≥ 1`. -/
lemma orliczL_half_le {u : ℝ} (hu : 0 < u) :
    orliczL (u / 2) ≤ (1 + Real.log 2) * orliczL u := by
  unfold orliczL
  have hu2 : 0 < u / 2 := by linarith
  have hA_pos : 0 < Real.exp (Real.exp 1) + 1 / u := by
    linarith [Real.exp_pos (Real.exp 1), div_pos one_pos hu]
  have hlogA_gt : Real.exp 1 < Real.log (Real.exp (Real.exp 1) + 1 / u) := exp_one_lt_log_arg hu
  have hlog2_lt_logA : Real.log 2 ≤ Real.log (Real.exp (Real.exp 1) + 1 / u) := by
    have he : (2 : ℝ) ≤ Real.exp (Real.exp 1) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 1 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
      rwa [Real.log_exp] at this
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have harg : Real.exp (Real.exp 1) + 1 / (u / 2) ≤ 2 * (Real.exp (Real.exp 1) + 1 / u) := by
    have : 1 / (u / 2) = 2 * (1 / u) := by field_simp [ne_of_gt hu]
    linarith [Real.exp_pos (Real.exp 1)]
  have hlog_step : Real.log (Real.exp (Real.exp 1) + 1 / (u / 2)) ≤
      2 * Real.log (Real.exp (Real.exp 1) + 1 / u) := by
    calc Real.log (Real.exp (Real.exp 1) + 1 / (u / 2))
        ≤ Real.log (2 * (Real.exp (Real.exp 1) + 1 / u)) :=
          Real.log_le_log (by linarith [Real.exp_pos (Real.exp 1), div_pos one_pos hu2]) harg
      _ = Real.log 2 + Real.log (Real.exp (Real.exp 1) + 1 / u) :=
          Real.log_mul (by norm_num) (ne_of_gt hA_pos)
      _ ≤ 2 * Real.log (Real.exp (Real.exp 1) + 1 / u) := by linarith
  have hL_ge1 : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + 1 / u)) := one_le_orliczL hu
  have hlog2_nn : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  calc Real.log (Real.log (Real.exp (Real.exp 1) + 1 / (u / 2)))
      ≤ Real.log (2 * Real.log (Real.exp (Real.exp 1) + 1 / u)) :=
        Real.log_le_log (lt_trans (Real.exp_pos 1) (exp_one_lt_log_arg hu2)) hlog_step
    _ = Real.log 2 + Real.log (Real.log (Real.exp (Real.exp 1) + 1 / u)) :=
        Real.log_mul (by norm_num) (ne_of_gt (lt_trans (Real.exp_pos 1) hlogA_gt))
    _ ≤ (1 + Real.log 2) * Real.log (Real.log (Real.exp (Real.exp 1) + 1 / u)) := by
        nlinarith

/-- Continuity of `t ↦ 2 * t / orliczL t` on `(0, ∞)`. -/
lemma continuousOn_orliczPsi_integrand (u : ℝ) :
    ContinuousOn (fun t : ℝ => 2 * t / orliczL t) (Set.Ioc 0 u) := by
  intro t ht
  have ht0 : 0 < t := ht.1
  have hL_cont : ContinuousAt orliczL t := by
    unfold orliczL
    have h1 : ContinuousAt (fun s : ℝ => Real.exp (Real.exp 1) + 1 / s) t :=
      continuousAt_const.add (continuousAt_const.div continuousAt_id (ne_of_gt ht0))
    have h2 : ContinuousAt (fun s : ℝ => Real.log (Real.exp (Real.exp 1) + 1 / s)) t :=
      h1.log (by linarith [Real.exp_pos (Real.exp 1), div_pos one_pos ht0])
    exact h2.log (ne_of_gt (lt_trans (Real.exp_pos 1) (exp_one_lt_log_arg ht0)))
  have hnum : ContinuousAt (fun s : ℝ => 2 * s) t := continuousAt_const.mul continuousAt_id
  exact (hnum.div hL_cont (ne_of_gt (orliczL_pos ht0))).continuousWithinAt

/-- Integrability of `t ↦ 2 * t / orliczL t` on `[0, u]` for `u ≥ 0`. -/
lemma intervalIntegrable_orliczPsi {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (fun t : ℝ => 2 * t / orliczL t) volume 0 u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · exact IntervalIntegrable.refl
  · apply IntervalIntegrable.mono_fun' ((continuous_const.mul continuous_id).intervalIntegrable 0 u)
    · have hmeas_Ioc : AEStronglyMeasurable (fun t => 2 * t / orliczL t)
          (volume.restrict (Set.Ioc 0 u)) :=
        (continuousOn_orliczPsi_integrand u).aestronglyMeasurable measurableSet_Ioc
      rwa [Set.uIoc_of_le hu]
    · rw [Set.uIoc_of_le hu]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hL : 1 ≤ orliczL t := one_le_orliczL ht.1
      have ht0 : 0 ≤ t := le_of_lt ht.1
      rw [Real.norm_of_nonneg (div_nonneg (by linarith) (le_of_lt (orliczL_pos ht.1)))]
      exact div_le_self (by linarith) hL

/-- `Ψ(0) = 0`. -/
@[simp] lemma orliczPsi_zero : orliczPsi 0 = 0 := by
  unfold orliczPsi
  simp

/-- Upper bound in (O1): `Ψ(u) ≤ u^2 / L(u)` for all `u > 0`. -/
theorem orliczPsi_le {u : ℝ} (hu : 0 < u) :
    orliczPsi u ≤ u ^ 2 / orliczL u := by
  unfold orliczPsi
  have h1 : IntervalIntegrable (fun t : ℝ => 2 * t / orliczL t) volume 0 u :=
    intervalIntegrable_orliczPsi (le_of_lt hu)
  have h2 : IntervalIntegrable (fun t : ℝ => 2 * t / orliczL u) volume 0 u :=
    ((continuous_const.mul continuous_id).div_const _).intervalIntegrable 0 u
  have hle : ∫ t in (0 : ℝ)..u, 2 * t / orliczL t ≤ ∫ t in (0 : ℝ)..u, 2 * t / orliczL u := by
    apply intervalIntegral.integral_mono_on (le_of_lt hu) h1 h2
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · exact div_le_div_of_nonneg_left (by linarith) (orliczL_pos hu) (orliczL_antitone ht_pos ht.2)
  have heval : ∫ t in (0 : ℝ)..u, 2 * t / orliczL u = u ^ 2 / orliczL u := by
    rw [intervalIntegral.integral_div]
    rw [show (fun t : ℝ => 2 * t) = fun t => 2 * t ^ 1 by ext t; ring]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  linarith

/-- Lower bound in (O1): `c * u^2 / L(u) ≤ Ψ(u)` for all `u > 0`,
    with explicit constant `c = (3 / 4) / (1 + log 2)`. -/
theorem orliczPsi_ge {u : ℝ} (hu : 0 < u) :
    ((3 / 4) / (1 + Real.log 2)) * (u ^ 2 / orliczL u) ≤ orliczPsi u := by
  unfold orliczPsi
  have hu2 : 0 < u / 2 := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_orliczPsi (le_of_lt hu2))
    ((intervalIntegrable_orliczPsi (le_of_lt hu)).mono_set (by
      rw [Set.uIcc_of_le (by linarith : u / 2 ≤ u), Set.uIcc_of_le (le_of_lt hu)]
      intro t ht; exact ⟨by linarith [ht.1], ht.2⟩))
  have hpart1 : 0 ≤ ∫ t in (0 : ℝ)..(u / 2), 2 * t / orliczL t := by
    apply intervalIntegral.integral_nonneg (le_of_lt hu2)
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · exact div_nonneg (by linarith) (le_of_lt (orliczL_pos ht_pos))
  have hint_const : IntervalIntegrable (fun t : ℝ => 2 * t / orliczL (u / 2)) volume (u / 2) u :=
    ((continuous_const.mul continuous_id).div_const _).intervalIntegrable (u / 2) u
  have hint_mid : IntervalIntegrable (fun t : ℝ => 2 * t / orliczL t) volume (u / 2) u :=
    (intervalIntegrable_orliczPsi (le_of_lt hu)).mono_set (by
      rw [Set.uIcc_of_le (by linarith : u / 2 ≤ u), Set.uIcc_of_le (le_of_lt hu)]
      intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)
  have hpart2 : ∫ t in (u / 2)..u, 2 * t / orliczL (u / 2) ≤
      ∫ t in (u / 2)..u, 2 * t / orliczL t := by
    apply intervalIntegral.integral_mono_on (by linarith : u / 2 ≤ u) hint_const hint_mid
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hu2 ht.1
    exact div_le_div_of_nonneg_left (by linarith) (orliczL_pos ht_pos)
      (orliczL_antitone hu2 ht.1)
  have heval : ∫ t in (u / 2)..u, 2 * t / orliczL (u / 2) =
      (3 / 4) * u ^ 2 / orliczL (u / 2) := by
    rw [intervalIntegral.integral_div]
    rw [show (fun t : ℝ => 2 * t) = fun t => 2 * t ^ 1 by ext t; ring]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hhalf := orliczL_half_le hu
  have h1log2 : 0 < 1 + Real.log 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hcmp : ((3 / 4) / (1 + Real.log 2)) * (u ^ 2 / orliczL u) ≤
      (3 / 4) * u ^ 2 / orliczL (u / 2) := by
    have hL_pos := orliczL_pos hu
    have hL2_pos := orliczL_pos hu2
    calc ((3 / 4) / (1 + Real.log 2)) * (u ^ 2 / orliczL u)
        = (3 / 4) * u ^ 2 / ((1 + Real.log 2) * orliczL u) := by
          field_simp [ne_of_gt h1log2, ne_of_gt hL_pos]; ring
      _ ≤ (3 / 4) * u ^ 2 / orliczL (u / 2) :=
          div_le_div_of_nonneg_left (by positivity) hL2_pos hhalf
  linarith

/-- Scaling inequality in (O1): `Ψ(s * u) ≤ s^2 * Ψ(u)` for `0 < s ≤ 1` and `u > 0`.
    Proof: change of variables `t = s * v` in `∫_0^{su} 2t / L(t) dt` and use `L(s v) ≥ L(v)`. -/
theorem orliczPsi_scale {s u : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hu : 0 < u) :
    orliczPsi (s * u) ≤ s ^ 2 * orliczPsi u := by
  unfold orliczPsi
  have hcov : ∫ t in (0 : ℝ)..(s * u), 2 * t / orliczL t =
      s * ∫ v in (0 : ℝ)..u, 2 * (s * v) / orliczL (s * v) := by
    have h := intervalIntegral.integral_comp_mul_left (fun t => 2 * t / orliczL t)
      (a := (0 : ℝ)) (b := u) (ne_of_gt hs0)
    simp only [mul_zero, smul_eq_mul] at h
    have hsne : s ≠ 0 := ne_of_gt hs0
    field_simp [hsne] at h ⊢
    linarith
  rw [hcov]
  have hint_lhs : IntervalIntegrable (fun v : ℝ => 2 * (s * v) / orliczL (s * v)) volume 0 u := by
    have h := (intervalIntegrable_orliczPsi (le_of_lt (mul_pos hs0 hu))).comp_mul_left s
    simpa [mul_zero, mul_div_cancel_left₀ u (ne_of_gt hs0)] using h
  have hint_rhs : IntervalIntegrable (fun v : ℝ => s * (2 * v / orliczL v)) volume 0 u :=
    (intervalIntegrable_orliczPsi (le_of_lt hu)).const_mul s
  have hle : ∫ v in (0 : ℝ)..u, 2 * (s * v) / orliczL (s * v) ≤
      ∫ v in (0 : ℝ)..u, s * (2 * v / orliczL v) := by
    apply intervalIntegral.integral_mono_on (le_of_lt hu) hint_lhs hint_rhs
    intro v hv
    rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
    · simp
    · have hL : orliczL v ≤ orliczL (s * v) :=
        orliczL_antitone (mul_pos hs0 hv_pos) (by nlinarith)
      calc 2 * (s * v) / orliczL (s * v)
          = s * (2 * v / orliczL (s * v)) := by ring
        _ ≤ s * (2 * v / orliczL v) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by linarith) (orliczL_pos hv_pos) hL)
              (le_of_lt hs0)
  rw [intervalIntegral.integral_const_mul] at hle
  have := mul_le_mul_of_nonneg_left hle (le_of_lt hs0)
  linarith

/-- Modular Luxemburg bound from Section 5:
    If `∑_i Ψ(v_i) ≤ W` with `v_i > 0` and `W ≥ 0`, then setting `b = max 1 (√W)`
    gives `∑_i Ψ(v_i / b) ≤ 1` (so `V^Ψ(M) ≤ max 1 (√W)`). -/
theorem modular_luxemburg_bound {m : ℕ} {v : Fin m → ℝ} {W : ℝ}
    (hv : ∀ i, 0 < v i) (hW_nn : 0 ≤ W)
    (hsum : ∑ i : Fin m, orliczPsi (v i) ≤ W) :
    let b := max 1 (√W)
    ∑ i : Fin m, orliczPsi (v i / b) ≤ 1 := by
  intro b
  have hb_ge1 : 1 ≤ b := le_max_left 1 (√W)
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge1
  have hinv_pos : 0 < b⁻¹ := inv_pos.mpr hb_pos
  have hinv_le1 : b⁻¹ ≤ 1 := (inv_le_one₀ hb_pos).mpr hb_ge1
  have hb_sq_ge : W ≤ b ^ 2 := by
    have hsqrt_le : √W ≤ b := le_max_right 1 (√W)
    calc W = √W ^ 2 := (Real.sq_sqrt hW_nn).symm
      _ ≤ b ^ 2 := by nlinarith [Real.sqrt_nonneg W]
  calc ∑ i : Fin m, orliczPsi (v i / b)
      = ∑ i : Fin m, orliczPsi (b⁻¹ * v i) := by
        congr 1; ext i; rw [div_eq_inv_mul]
    _ ≤ ∑ i : Fin m, (b⁻¹) ^ 2 * orliczPsi (v i) :=
        Finset.sum_le_sum (fun i _ => orliczPsi_scale hinv_pos hinv_le1 (hv i))
    _ = (b⁻¹) ^ 2 * ∑ i : Fin m, orliczPsi (v i) := by rw [← Finset.mul_sum]
    _ ≤ (b⁻¹) ^ 2 * W :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = W / b ^ 2 := by rw [inv_pow, div_eq_inv_mul]
    _ ≤ 1 := (div_le_one (by positivity)).mpr hb_sq_ge

/-- Endpoint-implies-growth key inequality from the end of Section 5:
    For `ε > 0` and `v ≥ 0`, `exp(-ε * v) * log(1 + ε * v) ≤ 1`
    and `log(2 + v) ≤ log(2 + ε⁻¹) + log(1 + ε * v)`. -/
theorem endpoint_growth_log_split {ε v : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) :
    Real.log (2 + v) ≤ Real.log (2 + ε⁻¹) + Real.log (1 + ε * v) := by
  have h1 : 0 < 2 + v := by linarith
  have h2 : 0 < (2 + ε⁻¹) * (1 + ε * v) := by positivity
  have hprod : 2 + v ≤ (2 + ε⁻¹) * (1 + ε * v) := by
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hexp : (2 + ε⁻¹) * (1 + ε * v) = 2 + v + ε⁻¹ + 2 * ε * v := by
      field_simp [hεne]; ring
    linarith [inv_pos.mpr hε, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hε)) hv]
  calc Real.log (2 + v)
      ≤ Real.log ((2 + ε⁻¹) * (1 + ε * v)) := Real.log_le_log h1 hprod
    _ = Real.log (2 + ε⁻¹) + Real.log (1 + ε * v) :=
        Real.log_mul (by positivity) (by positivity)

/-- For any `t ≥ 0`, `exp(-t) * log(1 + t) ≤ 1`. -/
lemma exp_neg_mul_log_one_add_le_one {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) * Real.log (1 + t) ≤ 1 := by
  have hlog : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
    linarith
  have ht_le : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h1 : Real.log (1 + t) ≤ Real.exp t := le_trans hlog ht_le
  calc Real.exp (-t) * Real.log (1 + t)
      ≤ Real.exp (-t) * Real.exp t :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-t)))
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Combined endpoint-to-growth bound: for `r > 2`, `ε = r - 2`, and `v ≥ 0`,
    `exp(-ε * v) * log(2 + v) ≤ log(2 + 1/(r-2)) + 1`. -/
theorem endpoint_implies_growth_bound {r v : ℝ} (hr : 2 < r) (hv : 0 ≤ v) :
    Real.exp (-(r - 2) * v) * Real.log (2 + v) ≤
      Real.log (2 + 1 / (r - 2)) + 1 := by
  have hε : 0 < r - 2 := by linarith
  have hsplit := endpoint_growth_log_split hε hv
  have hexp_le1 : Real.exp (-(r - 2) * v) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hlog_nn : 0 ≤ Real.log (2 + 1 / (r - 2)) :=
    le_of_lt (Real.log_pos (by linarith [div_pos one_pos hε]))
  have hterm1 : Real.exp (-(r - 2) * v) * Real.log (2 + 1 / (r - 2)) ≤
      Real.log (2 + 1 / (r - 2)) := by
    nlinarith
  have hterm2 : Real.exp (-(r - 2) * v) * Real.log (1 + (r - 2) * v) ≤ 1 := by
    have h := exp_neg_mul_log_one_add_le_one (mul_nonneg (le_of_lt hε) hv)
    rwa [← neg_mul] at h
  have hmul : Real.exp (-(r - 2) * v) * Real.log (2 + v) ≤
      Real.exp (-(r - 2) * v) * (Real.log (2 + 1 / (r - 2)) + Real.log (1 + (r - 2) * v)) := by
    rw [one_div]
    exact mul_le_mul_of_nonneg_left hsplit (le_of_lt (Real.exp_pos _))
  linarith

end R256
