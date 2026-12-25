import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# R263: Exact Shell Geometry, Phase Function, and Critical Annulus Lower Bounds

Formalizes Sections 3 and 4 of *The Critical Aperture for Poisson Maximal Functions*
(Peng, Tang, Zheng):
* Exact shell parameters for `r > 1`, `α ≥ 0`:
  `s = (r² + α²) / (1 + α²)`, `b = s / r`, `t = α (s - 1) / r`, `u_* = 1 / r`.
* Admissibility `r - b = α t`, optimality via Cauchy–Schwarz, and the exact
  quadratic factorization `D(1, u) = s (1 - u² + (u - u_*)²)`.
* Phase function `G(ρ, u) = (log r)/p + (1 - 1/p) log ρ + (1/2) log((1 - u²)/D(ρ, u))`.
* Central phase `G(1, u_*) = (log r)/p - (1/2) log s` and its derivative at `r = 1`:
  `∂_r G|_{r=1} = 1/p - 1/(1 + α²)`, strictly positive iff `α² > p - 1`.
* Exact partial derivatives `∂_ρ G`, `∂_u ∂_ρ G`, `∂_ρ² G`, and the loss identity at `ρ = 1`.
* Critical annulus scale `T = min(√d, |p - 1 - α²|⁻¹)` (with `T = √d` at `α² = p - 1`),
  the 5-term phase lower bound `d G ≥ -C'_p`, and the lower bound arithmetic
  yielding `c_p T^{1/(2p)}` and `c_p d^{1/(4p)}` at the critical aperture.
-/

noncomputable section

open Real Filter Topology

namespace R263

/-! ### Section 3: Exact shell geometry -/

/-- Optimal parameter `s = (r² + α²) / (1 + α²)`. -/
def shellS (r α : ℝ) : ℝ := (r ^ 2 + α ^ 2) / (1 + α ^ 2)

/-- Center radius `b = s / r`. -/
def shellB (r α : ℝ) : ℝ := shellS r α / r

/-- Height `t = α (s - 1) / r`. -/
def shellT (r α : ℝ) : ℝ := α * (shellS r α - 1) / r

/-- Optimal cosine `u_* = 1 / r`. -/
def shellUStar (r : ℝ) : ℝ := 1 / r

/-- Squared denominator `D(ρ, u) = t² + b² + ρ² - 2 b ρ u`. -/
def shellD (t b ρ u : ℝ) : ℝ := t ^ 2 + b ^ 2 + ρ ^ 2 - 2 * b * ρ * u

lemma shellS_pos (r α : ℝ) (hr : 0 < r) : 0 < shellS r α := by
  unfold shellS
  have : 0 < 1 + α ^ 2 := by nlinarith [sq_nonneg α]
  have : 0 < r ^ 2 + α ^ 2 := by nlinarith [sq_nonneg α]
  positivity

lemma shellS_gt_one {r α : ℝ} (hr : 1 < r) : 1 < shellS r α := by
  unfold shellS
  rw [one_lt_div (by nlinarith [sq_nonneg α])]
  nlinarith

lemma shellS_sub_one (r α : ℝ) :
    shellS r α - 1 = (r ^ 2 - 1) / (1 + α ^ 2) := by
  unfold shellS
  have hden : 1 + α ^ 2 ≠ 0 := by nlinarith [sq_nonneg α]
  field_simp

lemma shellT_pos {r α : ℝ} (hr : 1 < r) (hα : 0 < α) : 0 < shellT r α := by
  unfold shellT
  have h1 : 0 < shellS r α - 1 := by linarith [shellS_gt_one (α := α) hr]
  have hr0 : 0 < r := by linarith
  positivity

lemma shellT_nonneg {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α) : 0 ≤ shellT r α := by
  unfold shellT
  have h1 : 0 ≤ shellS r α - 1 := by
    rw [shellS_sub_one]
    have hnum : 0 ≤ r ^ 2 - 1 := by nlinarith
    have hden : 0 < 1 + α ^ 2 := by nlinarith [sq_nonneg α]
    exact div_nonneg hnum hden.le
  have hr0 : 0 < r := by linarith
  positivity

lemma shellB_pos {r α : ℝ} (hr : 0 < r) : 0 < shellB r α :=
  div_pos (shellS_pos r α hr) hr

lemma shellUStar_mem_Ioo {r : ℝ} (hr : 1 < r) :
    shellUStar r ∈ Set.Ioo (-1 : ℝ) 1 := by
  unfold shellUStar
  constructor
  · have : 0 < 1 / r := by positivity
    linarith
  · rw [div_lt_one (by linarith)]
    exact hr

/-- Admissibility on the boundary of the non-tangential cone:
`r - b = α t`. -/
theorem shell_admissible {r α : ℝ} (hr : r ≠ 0) :
    r - shellB r α = α * shellT r α := by
  unfold shellB shellT shellS
  have hden : 1 + α ^ 2 ≠ 0 := by nlinarith [sq_nonneg α]
  field_simp
  ring

/-- Identity `t² + b² + 1 = s + b² / s` for the chosen shell parameters. -/
theorem shell_sum_sq_eq {r α : ℝ} (hr : r ≠ 0) :
    (shellT r α) ^ 2 + (shellB r α) ^ 2 + 1 =
      shellS r α + (shellB r α) ^ 2 / shellS r α := by
  unfold shellT shellB shellS
  have hden : 1 + α ^ 2 ≠ 0 := by nlinarith [sq_nonneg α]
  have hnum : r ^ 2 + α ^ 2 ≠ 0 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    nlinarith [sq_nonneg α]
  field_simp
  ring

/-- Exact factorization at `ρ = 1` from Section 3 of R263:
`D(1, u) = s (1 - u² + (u - u_*)²)`. -/
theorem shellD_one_eq {r α : ℝ} (hr : r ≠ 0) (u : ℝ) :
    shellD (shellT r α) (shellB r α) 1 u =
      shellS r α * (1 - u ^ 2 + (u - shellUStar r) ^ 2) := by
  unfold shellD shellT shellB shellUStar shellS
  have hden : 1 + α ^ 2 ≠ 0 := by nlinarith [sq_nonneg α]
  field_simp
  ring

lemma shellD_one_uStar {r α : ℝ} (hr : r ≠ 0) :
    shellD (shellT r α) (shellB r α) 1 (shellUStar r) =
      shellS r α * (1 - (shellUStar r) ^ 2) := by
  rw [shellD_one_eq hr]
  ring

lemma shellD_one_pos {r α : ℝ} (hr : 1 < r) (u : ℝ) (hu : u ^ 2 < 1) :
    0 < shellD (shellT r α) (shellB r α) 1 u := by
  rw [shellD_one_eq (by linarith)]
  have hs : 0 < shellS r α := shellS_pos r α (by linarith)
  have : 0 < 1 - u ^ 2 + (u - shellUStar r) ^ 2 := by nlinarith [sq_nonneg (u - shellUStar r)]
  exact mul_pos hs this

/-- Cauchy–Schwarz optimality from Section 3 of R263:
If `s > 1` and `t² + (1 - 1/s) b² = s - 1`, then `(b + α t)² ≤ (1 + α²) s - α²`. -/
theorem shell_cauchy_schwarz {s b t α : ℝ} (hs : 1 < s)
    (h : t ^ 2 + (1 - 1 / s) * b ^ 2 = s - 1) :
    (b + α * t) ^ 2 ≤ (1 + α ^ 2) * s - α ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hsm1 : 0 < s - 1 := by linarith
  have h1 : (b + α * t) ^ 2 ≤
      (s / (s - 1) + α ^ 2) * ((1 - 1 / s) * b ^ 2 + t ^ 2) := by
    have hkey : (s / (s - 1) + α ^ 2) * ((1 - 1 / s) * b ^ 2 + t ^ 2) - (b + α * t) ^ 2 =
        (α * b * √((s - 1) / s) - t * √(s / (s - 1))) ^ 2 := by
      have ha : √((s - 1) / s) ^ 2 = (s - 1) / s := sq_sqrt (by positivity)
      have hb : √(s / (s - 1)) ^ 2 = s / (s - 1) := sq_sqrt (by positivity)
      have hab : √((s - 1) / s) * √(s / (s - 1)) = 1 := by
        rw [← sqrt_mul (by positivity)]
        have : (s - 1) / s * (s / (s - 1)) = 1 := by field_simp
        rw [this, sqrt_one]
      have hsub : 1 - 1 / s = (s - 1) / s := by field_simp
      rw [hsub]
      calc (s / (s - 1) + α ^ 2) * ((s - 1) / s * b ^ 2 + t ^ 2) - (b + α * t) ^ 2
          = α ^ 2 * b ^ 2 * ((s - 1) / s) - 2 * α * b * t + t ^ 2 * (s / (s - 1)) := by
            field_simp; ring
        _ = α ^ 2 * b ^ 2 * √((s - 1) / s) ^ 2 -
              2 * α * b * t * (√((s - 1) / s) * √(s / (s - 1))) +
              t ^ 2 * √(s / (s - 1)) ^ 2 := by rw [ha, hb, hab]; ring
        _ = (α * b * √((s - 1) / s) - t * √(s / (s - 1))) ^ 2 := by ring
    linarith [sq_nonneg (α * b * √((s - 1) / s) - t * √(s / (s - 1)))]
  have h2 : (1 - 1 / s) * b ^ 2 + t ^ 2 = s - 1 := by linarith
  rw [h2] at h1
  have h3 : (s / (s - 1) + α ^ 2) * (s - 1) = (1 + α ^ 2) * s - α ^ 2 := by
    field_simp; ring
  linarith

/-! ### Phase function and its derivatives -/

/-- Phase function from Section 3 of R263:
`G(ρ, u) = (log r)/p + (1 - 1/p) log ρ + (1/2) log((1 - u²)/D(ρ, u))`. -/
def phaseG (p r α ρ u : ℝ) : ℝ :=
  log r / p + (1 - 1 / p) * log ρ +
    (1 / 2 : ℝ) * log ((1 - u ^ 2) / shellD (shellT r α) (shellB r α) ρ u)

/-- Central phase `G(1, u_*) = (log r)/p - (1/2) log s`. -/
def centralPhase (p r α : ℝ) : ℝ :=
  log r / p - (1 / 2 : ℝ) * log (shellS r α)

theorem phaseG_at_center {p r α : ℝ} (hr : 1 < r) :
    phaseG p r α 1 (shellUStar r) = centralPhase p r α := by
  unfold phaseG centralPhase
  rw [log_one, mul_zero, add_zero, shellD_one_uStar (by linarith)]
  have h1u : 0 < 1 - (shellUStar r) ^ 2 := by
    have := shellUStar_mem_Ioo hr
    nlinarith [this.1, this.2]
  have hs : 0 < shellS r α := shellS_pos r α (by linarith)
  have hfrac : (1 - (shellUStar r) ^ 2) / (shellS r α * (1 - (shellUStar r) ^ 2)) =
      (shellS r α)⁻¹ := by
    field_simp
    ring
  rw [hfrac, log_inv]
  ring

/-- Loss in phase at `ρ = 1` relative to the central phase:
`G(1, u) - G(1, u_*) = -(1/2) log(1 + (u - u_*)² / (1 - u²))`. -/
theorem phaseG_one_loss {p r α u : ℝ} (hr : 1 < r) (hu : u ^ 2 < 1) :
    phaseG p r α 1 u - centralPhase p r α =
      -(1 / 2 : ℝ) * log (1 + (u - shellUStar r) ^ 2 / (1 - u ^ 2)) := by
  unfold phaseG centralPhase
  rw [log_one, mul_zero, add_zero, shellD_one_eq (by linarith)]
  have hs : 0 < shellS r α := shellS_pos r α (by linarith)
  have h1u : 0 < 1 - u ^ 2 := by linarith
  have hsum : 0 < 1 + (u - shellUStar r) ^ 2 / (1 - u ^ 2) := by positivity
  have hfrac : (1 - u ^ 2) / (shellS r α * (1 - u ^ 2 + (u - shellUStar r) ^ 2)) =
      (shellS r α * (1 + (u - shellUStar r) ^ 2 / (1 - u ^ 2)))⁻¹ := by
    have h1u' : 1 - u ^ 2 ≠ 0 := h1u.ne'
    field_simp
  rw [hfrac, log_inv, log_mul hs.ne' hsum.ne']
  ring

/-- Derivative of the central phase at `r = 1`:
`∂_r (log r / p - (1/2) log s)|_{r=1} = 1/p - 1/(1 + α²)`. -/
theorem hasDerivAt_centralPhase_one (p α : ℝ) :
    HasDerivAt (fun r => centralPhase p r α) (1 / p - 1 / (1 + α ^ 2)) 1 := by
  have h_logr : HasDerivAt (fun r : ℝ => log r / p) (1 / p) 1 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).div_const p
  have hden_pos : 0 < 1 + α ^ 2 := by nlinarith [sq_nonneg α]
  have h_s : HasDerivAt (fun r : ℝ => shellS r α) (2 / (1 + α ^ 2)) 1 := by
    unfold shellS
    have hpow : HasDerivAt (fun r : ℝ => r ^ 2 + α ^ 2) (2 * 1) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).add_const (α ^ 2)
    simpa using hpow.div_const (1 + α ^ 2)
  have hs1 : shellS 1 α = 1 := by
    unfold shellS; field_simp
  have h_logs : HasDerivAt (fun r : ℝ => (1 / 2 : ℝ) * log (shellS r α))
      (1 / (1 + α ^ 2)) 1 := by
    have hcomp := (hasDerivAt_log (by rw [hs1]; norm_num : shellS 1 α ≠ 0)).comp 1 h_s
    rw [hs1, inv_one, one_mul] at hcomp
    convert hcomp.const_mul (1 / 2 : ℝ) using 1
    ring
  exact h_logr.sub h_logs

/-- The first-order radial gain at `r = 1` is strictly positive iff `α² > p - 1`. -/
theorem deriv_centralPhase_pos_iff {p α : ℝ} (hp : 1 < p) :
    0 < 1 / p - 1 / (1 + α ^ 2) ↔ p - 1 < α ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hden : 0 < 1 + α ^ 2 := by nlinarith [sq_nonneg α]
  rw [sub_pos, one_div_lt_one_div hden hp0]
  constructor <;> intro h <;> linarith

/-- Above the critical threshold `α² > p - 1`, there exists `r₀ > 1` where the
central phase is strictly positive (driving the exponential lower bound `exp(d G)`). -/
theorem exists_pos_centralPhase_above_threshold {p α : ℝ} (hp : 1 < p)
    (hα : p - 1 < α ^ 2) :
    ∃ r₀ : ℝ, 1 < r₀ ∧ 0 < centralPhase p r₀ α := by
  have hder : 0 < 1 / p - 1 / (1 + α ^ 2) := (deriv_centralPhase_pos_iff hp).mpr hα
  have h0 : centralPhase p 1 α = 0 := by
    unfold centralPhase shellS
    simp [show (1 + α ^ 2) / (1 + α ^ 2) = 1 by field_simp]
  have hd := hasDerivAt_centralPhase_one p α
  have h_slope : Tendsto (fun r => (centralPhase p r α - centralPhase p 1 α) / (r - 1))
      (𝓝[>] 1) (𝓝 (1 / p - 1 / (1 + α ^ 2))) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 1 fun x hx => ne_of_gt hx)
    refine h1.congr fun r => by simp [slope_def_field]
  have h_ev : ∀ᶠ r in 𝓝[>] (1 : ℝ),
      0 < (centralPhase p r α - centralPhase p 1 α) / (r - 1) :=
    h_slope.eventually (Ioi_mem_nhds hder)
  have h_gt : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨r₀, hpos, hgt⟩ := (h_ev.and h_gt).exists
  refine ⟨r₀, hgt, ?_⟩
  rw [h0, sub_zero] at hpos
  have hrsub : 0 < r₀ - 1 := by linarith
  exact (div_pos_iff_of_pos_right hrsub).mp hpos

/-- First partial derivative `∂_ρ G(ρ, u) = (1 - 1/p) / ρ - (ρ - b u) / D(ρ, u)`. -/
theorem hasDerivAt_phaseG_rho {p r α ρ u : ℝ} (hρ : 0 < ρ) (hu : u ^ 2 < 1)
    (hD : 0 < shellD (shellT r α) (shellB r α) ρ u) :
    HasDerivAt (fun x => phaseG p r α x u)
      ((1 - 1 / p) / ρ - (ρ - shellB r α * u) / shellD (shellT r α) (shellB r α) ρ u) ρ := by
  set t := shellT r α
  set b := shellB r α
  set D := shellD t b ρ u
  have h1u : 0 < 1 - u ^ 2 := by linarith
  have hD_deriv : HasDerivAt (fun x : ℝ => shellD t b x u) (2 * (ρ - b * u)) ρ := by
    unfold shellD
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by
      simpa using hasDerivAt_pow 2 ρ
    have hlin : HasDerivAt (fun x : ℝ => 2 * b * x * u) (2 * b * u) ρ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_id ρ).const_mul (2 * b * u)
    convert (hpow.const_add (t ^ 2 + b ^ 2)).sub hlin using 1
    ring
  have hlog_rho : HasDerivAt (fun x : ℝ => (1 - 1 / p) * log x) ((1 - 1 / p) / ρ) ρ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_log hρ.ne').const_mul (1 - 1 / p)
  have hlog_frac : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * log ((1 - u ^ 2) / shellD t b x u))
      (-((ρ - b * u) / D)) ρ := by
    have h_quot : HasDerivAt (fun x : ℝ => (1 - u ^ 2) / shellD t b x u)
        (-((1 - u ^ 2) * (2 * (ρ - b * u))) / D ^ 2) ρ := by
      have hq := (hasDerivAt_const ρ (1 - u ^ 2)).div hD_deriv hD.ne'
      convert hq using 1
      ring
    have hcomp := (hasDerivAt_log (div_pos h1u hD).ne').comp ρ h_quot
    have hres := hcomp.const_mul (1 / 2 : ℝ)
    convert hres using 1
    have h1u' : 1 - u ^ 2 ≠ 0 := h1u.ne'
    have hD' : D ≠ 0 := hD.ne'
    field_simp
    ring
  have h_sum := (hlog_rho.const_add (log r / p)).add hlog_frac
  convert h_sum using 1

/-- Central value of `∂_ρ G` at `(1, u_*)`:
`∂_ρ G(1, u_*) = 1 - 1/p - α² / ((1 + α²) s)`. -/
theorem deriv_rho_phaseG_at_center {p r α : ℝ} (hr : 1 < r) :
    (1 - 1 / p) / 1 -
      (1 - shellB r α * shellUStar r) / shellD (shellT r α) (shellB r α) 1 (shellUStar r) =
      1 - 1 / p - α ^ 2 / ((1 + α ^ 2) * shellS r α) := by
  have hr0 : r ≠ 0 := by linarith
  have hden : 1 + α ^ 2 ≠ 0 := by nlinarith [sq_nonneg α]
  have hs : shellS r α ≠ 0 := (shellS_pos r α (by linarith)).ne'
  have hr1 : r ^ 2 - 1 ≠ 0 := by nlinarith
  rw [div_one, shellD_one_uStar hr0]
  unfold shellB shellUStar shellS
  field_simp
  ring

/-- Exact formula for `∂_u ∂_ρ G` from Section 4 of R263:
`∂_u (-(ρ - b u) / D) = (b D - 2 b ρ (ρ - b u)) / D²`. -/
theorem hasDerivAt_deriv_rho_u {t b ρ u : ℝ} (hD : shellD t b ρ u ≠ 0) :
    HasDerivAt (fun v => -((ρ - b * v) / shellD t b ρ v))
      ((b * shellD t b ρ u - 2 * b * ρ * (ρ - b * u)) / (shellD t b ρ u) ^ 2) u := by
  have hnum : HasDerivAt (fun v : ℝ => ρ - b * v) (-b) u := by
    have h1 : HasDerivAt (fun v : ℝ => b * v) b u := by
      simpa using (hasDerivAt_id u).const_mul b
    simpa using h1.const_sub ρ
  have hden : HasDerivAt (fun v : ℝ => shellD t b ρ v) (-(2 * b * ρ)) u := by
    unfold shellD
    have h1 : HasDerivAt (fun v : ℝ => 2 * b * ρ * v) (2 * b * ρ) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * b * ρ)
    simpa using h1.const_sub (t ^ 2 + b ^ 2 + ρ ^ 2)
  have hq := (hnum.div hden hD).neg
  convert hq using 1
  field_simp
  ring

/-- Exact formula for `∂_ρ² G` from Section 4 of R263:
`∂_ρ ((1 - 1/p)/ρ - (ρ - b u)/D) = -(1 - 1/p)/ρ² - (D - 2(ρ - b u)²)/D²`. -/
theorem hasDerivAt_deriv_rho_rho {p t b ρ u : ℝ} (hρ : ρ ≠ 0) (hD : shellD t b ρ u ≠ 0) :
    HasDerivAt (fun x => (1 - 1 / p) / x - (x - b * u) / shellD t b x u)
      (-(1 - 1 / p) / ρ ^ 2 - (shellD t b ρ u - 2 * (ρ - b * u) ^ 2) / (shellD t b ρ u) ^ 2) ρ := by
  have h1 : HasDerivAt (fun x : ℝ => (1 - 1 / p) / x) (-(1 - 1 / p) / ρ ^ 2) ρ := by
    convert (hasDerivAt_inv hρ).const_mul (1 - 1 / p) using 1
    ring
  have hnum : HasDerivAt (fun x : ℝ => x - b * u) 1 ρ :=
    (hasDerivAt_id ρ).sub_const (b * u)
  have hden : HasDerivAt (fun x : ℝ => shellD t b x u) (2 * (ρ - b * u)) ρ := by
    unfold shellD
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by
      simpa using hasDerivAt_pow 2 ρ
    have hlin : HasDerivAt (fun x : ℝ => 2 * b * x * u) (2 * b * u) ρ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_id ρ).const_mul (2 * b * u)
    convert (hpow.const_add (t ^ 2 + b ^ 2)).sub hlin using 1
    ring
  have h2 := hnum.div hden hD
  convert h1.sub h2 using 1
  field_simp
  ring

/-! ### Section 4: Critical annulus and the 5-term bound -/

/-- Critical annulus scale `T = min(√d, |p - 1 - α²|⁻¹)`, interpreting `1/0 = ∞`. -/
def criticalT (d : ℕ) (p α : ℝ) : ℝ :=
  if α ^ 2 = p - 1 then √(d : ℝ) else min (√(d : ℝ)) |p - 1 - α ^ 2|⁻¹

lemma criticalT_at_eq (d : ℕ) {p α : ℝ} (h : α ^ 2 = p - 1) :
    criticalT d p α = √(d : ℝ) := by
  simp [criticalT, h]

lemma criticalT_sq_le_d (d : ℕ) (p α : ℝ) :
    (criticalT d p α) ^ 2 ≤ (d : ℝ) := by
  unfold criticalT
  split_ifs
  · rw [sq_sqrt (Nat.cast_nonneg d)]
  · have hle : min (√(d : ℝ)) |p - 1 - α ^ 2|⁻¹ ≤ √(d : ℝ) := min_le_left _ _
    have hnn : 0 ≤ min (√(d : ℝ)) |p - 1 - α ^ 2|⁻¹ :=
      le_min (sqrt_nonneg _) (inv_nonneg.mpr (abs_nonneg _))
    calc (min (√(d : ℝ)) |p - 1 - α ^ 2|⁻¹) ^ 2
        ≤ (√(d : ℝ)) ^ 2 := by nlinarith
      _ = (d : ℝ) := sq_sqrt (Nat.cast_nonneg d)

lemma criticalT_mul_delta_le_one (d : ℕ) (p α : ℝ) :
    |p - 1 - α ^ 2| * criticalT d p α ≤ 1 := by
  unfold criticalT
  split_ifs with h
  · have : p - 1 - α ^ 2 = 0 := by linarith
    simp [this]
  · have hpos : 0 < |p - 1 - α ^ 2| := abs_pos.mpr (by intro heq; exact h (by linarith))
    have hle : min (√(d : ℝ)) |p - 1 - α ^ 2|⁻¹ ≤ |p - 1 - α ^ 2|⁻¹ := min_le_right _ _
    calc |p - 1 - α ^ 2| * min (√(d : ℝ)) |p - 1 - α ^ 2|⁻¹
        ≤ |p - 1 - α ^ 2| * |p - 1 - α ^ 2|⁻¹ := mul_le_mul_of_nonneg_left hle hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- The 5-term phase lower bound inequality from Section 4 of R263:
under `d ≥ 1`, `δ T ≤ 1`, `T² ≤ d`, `ε ≤ c T / d`, `w ≤ κ √(ε / d)`, and `1 ≤ d ε`,
all five contributions to `d G` are uniformly bounded in `(c, κ)`. -/
theorem five_term_bound {d δ T c κ ε w : ℝ}
    (hd : 1 ≤ d) (hδ : 0 ≤ δ) (hT : 1 ≤ T) (hc : 0 < c) (hκ : 0 < κ)
    (hε : 0 < ε) (hw : 0 ≤ w)
    (hδT : δ * T ≤ 1) (hTd : T ^ 2 ≤ d)
    (hε_hi : ε ≤ c * T / d) (hw_hi : w ≤ κ * √(ε / d)) (hdε : 1 ≤ d * ε) :
    d * (δ * ε + ε ^ 2 + (δ + ε) * w + w ^ 2 / ε) ≤
      c + c ^ 2 + κ * √c + κ * c * √c + κ ^ 2 := by
  have hT_pos : 0 < T := by linarith
  have hd_pos : 0 < d := by linarith
  -- Term 1: d δ ε ≤ c
  have ht1 : d * δ * ε ≤ c := by
    have h1 : d * ε ≤ c * T := by
      have := (le_div_iff₀ hd_pos).mp hε_hi; linarith
    calc d * δ * ε = δ * (d * ε) := by ring
      _ ≤ δ * (c * T) := mul_le_mul_of_nonneg_left h1 hδ
      _ = c * (δ * T) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hδT hc.le
      _ = c := mul_one c
  -- Term 2: d ε² ≤ c²
  have ht2 : d * ε ^ 2 ≤ c ^ 2 := by
    have h1 : d * ε ≤ c * T := by
      have := (le_div_iff₀ hd_pos).mp hε_hi; linarith
    have h2 : (d * ε) ^ 2 ≤ (c * T) ^ 2 := by nlinarith
    have h3 : d * (d * ε ^ 2) ≤ c ^ 2 * d := by nlinarith
    nlinarith
  -- Helper: √(ε / d) ≤ √(c * T) / d
  have hsqrt_w : √(ε / d) ≤ √(c * T) / d := by
    have h1 : ε / d ≤ c * T / d ^ 2 := by
      rw [div_le_div_iff₀ hd_pos (sq_pos_of_pos hd_pos)]
      have := (le_div_iff₀ hd_pos).mp hε_hi
      nlinarith
    calc √(ε / d) ≤ √(c * T / d ^ 2) := sqrt_le_sqrt h1
      _ = √(c * T) / √(d ^ 2) := sqrt_div (by positivity) _
      _ = √(c * T) / d := by rw [sqrt_sq hd_pos.le]
  -- Helper: √T ≤ T since 1 ≤ T
  have hT_sqrt_le : √T ≤ T := by
    calc √T = √T * 1 := by ring
      _ ≤ √T * √T := mul_le_mul_of_nonneg_left (by rw [← sqrt_one]; exact sqrt_le_sqrt hT)
          (sqrt_nonneg T)
      _ = T := mul_self_sqrt hT_pos.le
  -- Term 3: d δ w ≤ κ √c
  have ht3 : d * δ * w ≤ κ * √c := by
    have h1 : d * w ≤ κ * √(c * T) := by
      have h2 : w ≤ κ * (√(c * T) / d) := hw_hi.trans (mul_le_mul_of_nonneg_left hsqrt_w hκ.le)
      have h3 : d * (κ * (√(c * T) / d)) = κ * √(c * T) := by field_simp
      linarith [mul_le_mul_of_nonneg_left h2 hd_pos.le]
    have hδsT : δ * √T ≤ 1 := by
      calc δ * √T ≤ δ * T := mul_le_mul_of_nonneg_left hT_sqrt_le hδ
        _ ≤ 1 := hδT
    calc d * δ * w = δ * (d * w) := by ring
      _ ≤ δ * (κ * √(c * T)) := mul_le_mul_of_nonneg_left h1 hδ
      _ = κ * √c * (δ * √T) := by rw [sqrt_mul hc.le]; ring
      _ ≤ κ * √c * 1 := mul_le_mul_of_nonneg_left hδsT (by positivity)
      _ = κ * √c := mul_one _
  -- Term 4: d ε w ≤ κ c √c
  have ht4 : d * ε * w ≤ κ * c * √c := by
    have h1 : d * w ≤ κ * √(c * T) := by
      have h2 : w ≤ κ * (√(c * T) / d) := hw_hi.trans (mul_le_mul_of_nonneg_left hsqrt_w hκ.le)
      have h3 : d * (κ * (√(c * T) / d)) = κ * √(c * T) := by field_simp
      linarith [mul_le_mul_of_nonneg_left h2 hd_pos.le]
    have hratio : T * √T / d ≤ 1 := by
      rw [div_le_one hd_pos]
      calc T * √T ≤ T * T := mul_le_mul_of_nonneg_left hT_sqrt_le hT_pos.le
        _ = T ^ 2 := by ring
        _ ≤ d := hTd
    calc d * ε * w = ε * (d * w) := by ring
      _ ≤ (c * T / d) * (κ * √(c * T)) := mul_le_mul hε_hi h1 (by positivity) (by positivity)
      _ = κ * c * √c * (T * √T / d) := by rw [sqrt_mul hc.le]; ring
      _ ≤ κ * c * √c * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = κ * c * √c := mul_one _
  -- Term 5: d w² / ε ≤ κ²
  have ht5 : d * w ^ 2 / ε ≤ κ ^ 2 := by
    have hwsq : w ^ 2 ≤ κ ^ 2 * (ε / d) := by
      calc w ^ 2 ≤ (κ * √(ε / d)) ^ 2 := by nlinarith
        _ = κ ^ 2 * (√(ε / d)) ^ 2 := by ring
        _ = κ ^ 2 * (ε / d) := by rw [sq_sqrt (by positivity)]
    have h1 : d * w ^ 2 ≤ κ ^ 2 * ε := by
      have := mul_le_mul_of_nonneg_left hwsq hd_pos.le
      have : d * (κ ^ 2 * (ε / d)) = κ ^ 2 * ε := by field_simp
      linarith
    exact (div_le_iff₀ hε).mpr h1
  have h_expand : d * (δ * ε + ε ^ 2 + (δ + ε) * w + w ^ 2 / ε) =
      d * δ * ε + d * ε ^ 2 + d * δ * w + d * ε * w + d * w ^ 2 / ε := by ring
  rw [h_expand]
  linarith

/-- Lower bound arithmetic from Section 4 of R263:
if `normN^p * (c₂ * v_d * √T) ≥ c₃ * v_d * T` with `p > 0, v_d > 0, T > 0, c₂ > 0, c₃ > 0`,
then `normN ≥ (c₃ / c₂)^(1/p) * T^(1/(2p))`. -/
theorem norm_lower_bound_from_annulus {normN p vd T c₂ c₃ : ℝ}
    (hnorm : 0 ≤ normN) (hp : 0 < p) (hvd : 0 < vd) (hT : 0 < T)
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hineq : c₃ * vd * T ≤ normN ^ p * (c₂ * vd * √T)) :
    (c₃ / c₂) ^ (1 / p) * T ^ (1 / (2 * p)) ≤ normN := by
  have h1 : (c₃ / c₂) * √T ≤ normN ^ p := by
    have hsr : 0 < √T := sqrt_pos.mpr hT
    have hsq : √T * √T = T := mul_self_sqrt hT.le
    have h2 : c₃ * vd * √T ≤ normN ^ p * (c₂ * vd) := by
      have hmul : (c₃ * vd * √T) * √T ≤ (normN ^ p * (c₂ * vd)) * √T := by
        calc (c₃ * vd * √T) * √T = c₃ * vd * (√T * √T) := by ring
          _ = c₃ * vd * T := by rw [hsq]
          _ ≤ normN ^ p * (c₂ * vd * √T) := hineq
          _ = (normN ^ p * (c₂ * vd)) * √T := by ring
      exact le_of_mul_le_mul_right hmul hsr
    have h3 : c₃ * √T ≤ normN ^ p * c₂ := by
      have hmul : (c₃ * √T) * vd ≤ (normN ^ p * c₂) * vd := by linarith
      exact le_of_mul_le_mul_right hmul hvd
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂]
    exact h3
  have h2 := rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← rpow_mul hnorm, mul_one_div_cancel hp.ne', rpow_one,
      mul_rpow (by positivity) (sqrt_nonneg T),
      sqrt_eq_rpow, ← rpow_mul hT.le] at h2
  convert h2 using 2
  ring

/-- At the critical aperture `α² = p - 1`, `T = √d`, so `T^{1/(2p)} = d^{1/(4p)}`. -/
theorem critical_aperture_exponent {d : ℕ} {p : ℝ} (hp : 0 < p) :
    (√(d : ℝ)) ^ (1 / (2 * p)) = (d : ℝ) ^ (1 / (4 * p)) := by
  rw [sqrt_eq_rpow, ← rpow_mul (Nat.cast_nonneg d)]
  congr 1
  field_simp
  ring

end R263

end
