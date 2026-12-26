import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

namespace R193

open Real MeasureTheory Set Filter Topology

/-- Survival function of the standard exponential law (`θ = 0`). -/
noncomputable def expSurv (w : ℝ) : ℝ :=
  if w ≤ 0 then 1 else Real.exp (-w)

/-- Survival function of the simplex marginal law (`θ = 1 / n`, `n ≥ 1`). -/
noncomputable def simplexSurv (n : ℕ) (w : ℝ) : ℝ :=
  if w ≤ 0 then 1 else (max 0 (1 - w / (n : ℝ))) ^ n

/-- Density of the exponential law on `[0, ∞)`. -/
noncomputable def expPdf (w : ℝ) : ℝ :=
  Real.exp (-w)

/-- Density of the simplex marginal law on `[0, ∞)` (vanishes for `w ≥ n`). -/
noncomputable def simplexPdf (n : ℕ) (w : ℝ) : ℝ :=
  (max 0 (1 - w / (n : ℝ))) ^ (n - 1)

/-- Closed-form moment `m_h = Γ(1 + h)` of the exponential law. -/
noncomputable def expMoment (h : ℝ) : ℝ :=
  Real.Gamma (1 + h)

/-- Closed-form moment `m_h = n^h * Γ(1 + h) * Γ(1 + n) / Γ(1 + n + h)` of the simplex law. -/
noncomputable def simplexMoment (n : ℕ) (h : ℝ) : ℝ :=
  (n : ℝ) ^ h * Real.Gamma (1 + h) * Real.Gamma (1 + (n : ℝ)) / Real.Gamma (1 + (n : ℝ) + h)

/-! ### Exponential law moments and bounds -/

lemma expSurv_eq {w : ℝ} (hw : 0 ≤ w) : expSurv w = Real.exp (-w) := by
  unfold expSurv
  split_ifs with h
  · have : w = 0 := le_antisymm h hw
    simp [this]
  · rfl

lemma expSurv_pos (w : ℝ) : 0 < expSurv w := by
  unfold expSurv
  split_ifs
  · exact zero_lt_one
  · exact Real.exp_pos _

lemma expSurv_le_one (w : ℝ) : expSurv w ≤ 1 := by
  unfold expSurv
  split_ifs with h
  · exact le_rfl
  · exact Real.exp_le_one_iff.mpr (by linarith)

lemma expCdf_le_self {w : ℝ} (hw : 0 ≤ w) : 1 - expSurv w ≤ w := by
  rw [expSurv_eq hw]
  have h := Real.add_one_le_exp (-w)
  linarith

lemma exp_quantile_ge {p t : ℝ} (ht : 0 ≤ t) (hp : 1 - expSurv t = p) : p ≤ t := by
  rw [← hp]
  exact expCdf_le_self ht

/-- Exact moment identity for the exponential law (`θ = 0`):
`∫_{0}^{∞} w^h e^{-w} dw = Γ(1 + h)` for all `h > -1`. -/
theorem expMoment_eq_integral {h : ℝ} (hh : -1 < h) :
    ∫ w in Set.Ioi (0 : ℝ), w ^ h * expPdf w = expMoment h := by
  unfold expMoment expPdf
  have hpos : 0 < 1 + h := by linarith
  rw [Real.Gamma_eq_integral hpos]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
  rw [show 1 + h - 1 = h by ring, mul_comm]

lemma expMoment_pos {h : ℝ} (hh : 0 < h) : 0 < expMoment h := by
  unfold expMoment
  exact Real.Gamma_pos_of_pos (by linarith)

/-! ### Simplex law moments and bounds -/

lemma simplexSurv_eq {n : ℕ} {w : ℝ} (hw : 0 ≤ w) :
    simplexSurv n w = (max 0 (1 - w / (n : ℝ))) ^ n := by
  unfold simplexSurv
  split_ifs with h
  · have : w = 0 := le_antisymm h hw
    simp [this]
  · rfl

lemma simplexSurv_nonneg (n : ℕ) (w : ℝ) : 0 ≤ simplexSurv n w := by
  unfold simplexSurv
  split_ifs
  · exact zero_le_one
  · exact pow_nonneg (le_max_left _ _) _

lemma simplexSurv_le_one (n : ℕ) (w : ℝ) : simplexSurv n w ≤ 1 := by
  unfold simplexSurv
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < w := lt_of_not_ge h
    have hdiv : 0 ≤ w / (n : ℝ) := div_nonneg (le_of_lt hpos) (Nat.cast_nonneg n)
    have hmax_le : max 0 (1 - w / (n : ℝ)) ≤ 1 := max_le zero_le_one (by linarith)
    exact pow_le_one₀ (le_max_left _ _) hmax_le

/-- Bernoulli's inequality: `(1 - x)^n ≥ 1 - n * x` for `0 ≤ x ≤ 1`. -/
lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_one_sub_pow hx0 hx1 n
    have hnn : 0 ≤ 1 - x := by linarith
    calc
      1 - ((n + 1 : ℕ) : ℝ) * x
          = (1 - (n : ℝ) * x) - x := by push_cast; ring
      _ ≤ (1 - (n : ℝ) * x) * (1 - x) := by
            have : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
            nlinarith
      _ ≤ (1 - x) ^ n * (1 - x) := by gcongr
      _ = (1 - x) ^ (n + 1) := by ring

lemma simplexCdf_le_self {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 0 ≤ w) :
    1 - simplexSurv n w ≤ w := by
  rw [simplexSurv_eq hw]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  by_cases hwn : w ≤ (n : ℝ)
  · have hx0 : 0 ≤ w / (n : ℝ) := div_nonneg hw (le_of_lt hn_pos)
    have hx1 : w / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hwn
    have hsub : 0 ≤ 1 - w / (n : ℝ) := by linarith
    rw [max_eq_right hsub]
    have hb := one_sub_mul_le_one_sub_pow hx0 hx1 n
    have hmul : (n : ℝ) * (w / (n : ℝ)) = w := by field_simp
    linarith
  · push_neg at hwn
    have hsub : 1 - w / (n : ℝ) ≤ 0 := by
      have : 1 < w / (n : ℝ) := (one_lt_div hn_pos).mpr hwn
      linarith
    rw [max_eq_left hsub, zero_pow (by omega : n ≠ 0)]
    linarith

lemma simplex_quantile_ge {n : ℕ} (hn : 1 ≤ n) {p t : ℝ} (ht : 0 ≤ t)
    (hp : 1 - simplexSurv n t = p) : p ≤ t := by
  rw [← hp]
  exact simplexCdf_le_self hn ht

/-- Real Beta integral identity derived from `Complex.Gamma_mul_Gamma_eq_betaIntegral`. -/
lemma real_beta_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hre_a : (0 : ℝ) < ((a : ℂ)).re := by simpa using ha
  have hre_b : (0 : ℝ) < ((b : ℂ)).re := by simpa using hb
  have hC := Complex.Gamma_mul_Gamma_eq_betaIntegral hre_a hre_b
  have hGpos : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (by linarith)
  have hcast_eq :
      Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu0, Complex.ofReal_cpow hu1]
    push_cast
    rfl
  rw [hcast_eq] at hC
  have hC' : ((Real.Gamma a * Real.Gamma b : ℝ) : ℂ) =
      ((Real.Gamma (a + b) * ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) := by
    simpa [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.ofReal_mul] using hC
  have hR : Real.Gamma a * Real.Gamma b =
      Real.Gamma (a + b) * ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (b - 1) :=
    Complex.ofReal_injective hC'
  exact (eq_div_iff (ne_of_gt hGpos)).mpr (by linarith)

/-- Exact moment identity for the simplex marginal law (`θ = 1 / n`, `n ≥ 1`):
`∫_{0}^{n} w^h (1 - w/n)^{n-1} dw = n^h * Γ(1 + h) * Γ(1 + n) / Γ(1 + n + h)` for `h > 0`. -/
theorem simplexMoment_eq_integral {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    ∫ w in (0 : ℝ)..(n : ℝ), w ^ h * (1 - w / (n : ℝ)) ^ (n - 1) = simplexMoment n h := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hsub :
      ∫ w in (0 : ℝ)..(n : ℝ), w ^ h * (1 - w / (n : ℝ)) ^ (n - 1) =
      (n : ℝ) * ∫ u in (0 : ℝ)..1, ((n : ℝ) * u) ^ h * (1 - u) ^ (n - 1) := by
    have hch := intervalIntegral.integral_comp_mul_left
      (f := fun w : ℝ => w ^ h * (1 - w / (n : ℝ)) ^ (n - 1))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (n : ℝ)) hne
    rw [mul_zero, mul_one] at hch
    have hsimp :
        ∫ u in (0 : ℝ)..1, ((n : ℝ) * u) ^ h * (1 - ((n : ℝ) * u) / (n : ℝ)) ^ (n - 1) =
        ∫ u in (0 : ℝ)..1, ((n : ℝ) * u) ^ h * (1 - u) ^ (n - 1) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [mul_div_cancel_left₀ u hne]
    rw [hsimp] at hch
    rw [hch, smul_eq_mul]
    field_simp
    ring
  rw [hsub]
  have hfactor :
      ∫ u in (0 : ℝ)..1, ((n : ℝ) * u) ^ h * (1 - u) ^ (n - 1) =
      (n : ℝ) ^ h * ∫ u in (0 : ℝ)..1, u ^ ((1 + h) - 1) * (1 - u) ^ ((n : ℝ) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hmul : ((n : ℝ) * u) ^ h = (n : ℝ) ^ h * u ^ h :=
      Real.mul_rpow (le_of_lt hn_pos) hu.1
    have hpow_nat : (1 - u) ^ ((n : ℝ) - 1) = (1 - u) ^ (n - 1) := by
      rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub hn]; simp,
          Real.rpow_natCast]
    rw [hmul, hpow_nat, show (1 + h) - 1 = h by ring]
    ring
  rw [hfactor, real_beta_integral (by linarith) hn_pos]
  unfold simplexMoment
  have hGn : Real.Gamma (1 + (n : ℝ)) = (n : ℝ) * Real.Gamma (n : ℝ) := by
    rw [show 1 + (n : ℝ) = (n : ℝ) + 1 by ring]
    exact Real.Gamma_add_one (ne_of_gt hn_pos)
  rw [hGn, show (1 + h) + (n : ℝ) = 1 + (n : ℝ) + h by ring]
  ring

lemma simplexMoment_pos {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    0 < simplexMoment n h := by
  unfold simplexMoment
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) ^ h := Real.rpow_pos_of_pos hn_pos h
  have h2 : 0 < Real.Gamma (1 + h) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (1 + (n : ℝ)) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma (1 + (n : ℝ) + h) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-! ### Truncated quantile moment lower bound (Section 3, eq. 3.2) -/

/-- If `Q(v) ≥ v` for all `v ∈ [0, p]`, then `∫_0^p Q(v)^h dv ≥ p^(h+1) / (h+1)`. -/
theorem trunc_moment_ge {Q : ℝ → ℝ} {p h : ℝ} (hp : 0 ≤ p) (hh : 0 < h)
    (hQ : ∀ v ∈ Set.Icc (0 : ℝ) p, v ≤ Q v)
    (hInt : IntervalIntegrable (fun v => (Q v) ^ h) volume 0 p) :
    p ^ (h + 1) / (h + 1) ≤ ∫ v in (0 : ℝ)..p, (Q v) ^ h := by
  have hint_pow : ∫ v in (0 : ℝ)..p, v ^ h = p ^ (h + 1) / (h + 1) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < h))]
    have h0 : (0 : ℝ) ^ (h + 1) = 0 := Real.zero_rpow (by linarith)
    simp [h0]
  rw [← hint_pow]
  refine intervalIntegral.integral_mono_on hp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < h)) hInt ?_
  intro v hv
  exact Real.rpow_le_rpow hv.1 (hQ v hv) (le_of_lt hh)

end R193
