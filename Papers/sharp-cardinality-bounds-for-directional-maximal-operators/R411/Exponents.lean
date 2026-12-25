import Mathlib

/-!
# R411.Exponents

Exponents, ordering inequalities, Marcinkiewicz interpolation algebra,
logarithmic absorption, and geometric sum collapse for:
*Sharp Cardinality Bounds for Directional Maximal Operators* (Peng, Tang, Zheng).
-/

namespace R411

noncomputable section

/-- The sharp `L²` cardinality exponent `a_n = (n - 2) / (2 * (n - 1))`. -/
def an (n : ℕ) : ℝ :=
  ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1))

/-- The sharp `L^p` cardinality exponent `e_{n,p} = (n / p - 1) / (n - 1)`. -/
def en (n : ℕ) (p : ℝ) : ℝ :=
  ((n : ℝ) / p - 1) / ((n : ℝ) - 1)

/-- Chan tree crossing exponent `α(d) = 1 - 1 / d`. -/
def α (d : ℕ) : ℝ :=
  1 - 1 / (d : ℝ)

/-- Lower-dimensional crossing exponent `α₀(d) = 1 - 1 / (d - 1)`. -/
def α0 (d : ℕ) : ℝ :=
  1 - 1 / ((d : ℝ) - 1)

/-- Midpoint exponent `β(d) = (α(d) + α₀(d)) / 2`. -/
def β (d : ℕ) : ℝ :=
  (α d + α0 d) / 2

/-- Sub-midpoint exponent `γ(d) = (α₀(d) + β(d)) / 2`. -/
def γ (d : ℕ) : ℝ :=
  (α0 d + β d) / 2

/-! ### Basic properties of `a_n` and `e_{n,p}` -/

theorem an_pos {n : ℕ} (hn : 3 ≤ n) : 0 < an n := by
  unfold an
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos (by linarith) (by linarith)

theorem an_lt_half {n : ℕ} (hn : 3 ≤ n) : an n < 1 / 2 := by
  unfold an
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * ((n : ℝ) - 1) := by linarith
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem en_two (n : ℕ) : en n 2 = an n := by
  unfold en an
  by_cases hn : (n : ℝ) - 1 = 0
  · simp [hn]
  · field_simp [hn]

theorem en_one {n : ℕ} (hn : 2 ≤ n) : en n 1 = 1 := by
  unfold en
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne]

/-- Exact Marcinkiewicz interpolation exponent identity (Section 6):
for `1 < p < 2` and `θ = 2 - 2 / p`, `(1 - θ) * 1 + θ * a_n = e_{n,p}`. -/
theorem marcinkiewicz_exponent {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    let θ := 2 - 2 / p
    (1 - θ) * 1 + θ * an n = en n p := by
  dsimp only
  unfold an en
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne, hp.ne']
  ring

theorem interp_param_bounds {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    0 < 2 - 2 / p ∧ 2 - 2 / p < 1 := by
  constructor
  · have : 2 / p < 2 := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < p)]
      linarith
    linarith
  · have : 1 < 2 / p := by
      rw [lt_div_iff₀ (by linarith : (0 : ℝ) < p)]
      linarith
    linarith

/-- Thin subspace exponent matching (Theorem 1.3):
for `c = m - k ≥ 2` and `a = c + 1`, `e_{a, p} = ((c + 1) / p - 1) / c`. -/
theorem thin_subspace_exponent {c : ℕ} (p : ℝ) :
    en (c + 1) p = (((c : ℝ) + 1) / p - 1) / (c : ℝ) := by
  unfold en
  push_cast
  ring

theorem thin_subspace_L2_exponent {c : ℕ} :
    en (c + 1) 2 = ((c : ℝ) - 1) / (2 * (c : ℝ)) := by
  rw [en_two]
  unfold an
  push_cast
  ring

/-! ### Chan tree exponents (equation (2.1)) -/

theorem α0_lt_α {d : ℕ} (hd : 2 ≤ d) : α0 d < α d := by
  unfold α α0
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : (d : ℝ) - 1 < (d : ℝ) := by linarith
  have hdiv : 1 / (d : ℝ) < 1 / ((d : ℝ) - 1) := one_div_lt_one_div_of_lt h1 h2
  linarith

theorem α0_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ α0 d := by
  unfold α0
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : 1 / ((d : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith : (0 : ℝ) < (d : ℝ) - 1)]
    linarith
  linarith

theorem α0_pos {d : ℕ} (hd : 3 ≤ d) : 0 < α0 d := by
  unfold α0
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : 1 / ((d : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith : (0 : ℝ) < (d : ℝ) - 1)]
    linarith
  linarith

/-- Ordering of the four tree exponents: `0 < γ(d) < β(d) < α(d)` for all `d ≥ 2`. -/
theorem tree_exponents_order {d : ℕ} (hd : 2 ≤ d) :
    0 < γ d ∧ γ d < β d ∧ β d < α d := by
  have hα0_α : α0 d < α d := α0_lt_α hd
  have hα0_nn : 0 ≤ α0 d := α0_nonneg hd
  unfold γ β
  refine ⟨by linarith, by linarith, by linarith⟩

theorem α0_lt_γ {d : ℕ} (hd : 2 ≤ d) : α0 d < γ d := by
  have h := α0_lt_α hd
  unfold γ β
  linarith

/-- Relation between `α(d)` and `a_{d+1}`: `α(d) / 2 = a_{d+1}`. -/
theorem α_half_eq_an_succ {d : ℕ} (hd : 1 ≤ d) : α d / 2 = an (d + 1) := by
  unfold α an
  push_cast
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hne : (d : ℝ) ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Relation between `α₀(d)` and `a_d`: `α₀(d) / 2 = a_d`. -/
theorem α0_half_eq_an {d : ℕ} (hd : 2 ≤ d) : α0 d / 2 = an d := by
  unfold α0 an
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hne : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Inductive exponent comparison: for `d ≥ 2`, `a_d ≤ γ(d) / 2`. -/
theorem an_le_γ_half {d : ℕ} (hd : 2 ≤ d) : an d ≤ γ d / 2 := by
  rw [← α0_half_eq_an hd]
  have h := α0_lt_γ hd
  linarith

/-! ### Logarithmic absorption and geometric sums -/

/-- For every `δ > 0`, `log(2 + x) ≤ (1 / δ) * (2 + x)^δ` for all `x ≥ 0`. -/
theorem log_le_rpow_div {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    Real.log (2 + x) ≤ (2 + x) ^ δ / δ := by
  have hpos : 0 < 2 + x := by linarith
  have h1 : Real.log ((2 + x) ^ δ) ≤ (2 + x) ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos δ)
  rw [Real.log_rpow hpos] at h1
  rw [le_div_iff₀ hδ]
  linarith

/-- For every `δ > 0`, there is a constant `C > 0` such that
`log(2 + q) ≤ C * q^δ` for all `q ≥ 1`. -/
theorem log_two_add_le_const_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → Real.log (2 + q) ≤ C * q ^ δ := by
  refine ⟨(3 : ℝ) ^ δ / δ, by positivity, fun q hq => ?_⟩
  have h1 : Real.log (2 + q) ≤ (2 + q) ^ δ / δ := log_le_rpow_div hδ (by linarith)
  have h2 : 2 + q ≤ 3 * q := by linarith
  have h3 : (2 + q) ^ δ ≤ (3 * q) ^ δ := Real.rpow_le_rpow (by linarith) h2 hδ.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by linarith : (0 : ℝ) ≤ q)] at h3
  calc
    Real.log (2 + q) ≤ (2 + q) ^ δ / δ := h1
    _ ≤ ((3 : ℝ) ^ δ * q ^ δ) / δ := div_le_div_of_nonneg_right h3 hδ.le
    _ = ((3 : ℝ) ^ δ / δ) * q ^ δ := by ring

/-- For every `δ > 0`, there is a constant `C > 0` such that
`√(log(2 + q)) ≤ C * q^δ` for all `q ≥ 1`. -/
theorem sqrt_log_two_add_le_const_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → Real.sqrt (Real.log (2 + q)) ≤ C * q ^ δ := by
  obtain ⟨C₀, hC₀, hbound⟩ := log_two_add_le_const_rpow (δ := 2 * δ) (by linarith)
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun q hq => ?_⟩
  have h := hbound q hq
  calc
    Real.sqrt (Real.log (2 + q))
        ≤ Real.sqrt (C₀ * q ^ (2 * δ)) := Real.sqrt_le_sqrt h
    _ = Real.sqrt C₀ * Real.sqrt (q ^ (2 * δ)) := Real.sqrt_mul hC₀.le _
    _ = Real.sqrt C₀ * q ^ δ := by
          congr 1
          rw [show (2 : ℝ) * δ = δ + δ by ring, Real.rpow_add (by linarith : 0 < q)]
          exact Real.sqrt_mul_self (Real.rpow_nonneg (by linarith : 0 ≤ q) δ)

/-- For any `r > 1` and `J : ℕ`, the geometric sum satisfies
`∑ j ∈ Finset.range (J + 1), r^j ≤ (r / (r - 1)) * r^J`. -/
theorem geom_sum_le_const_mul_top {r : ℝ} (hr : 1 < r) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), r ^ j ≤ (r / (r - 1)) * r ^ J := by
  have hne : r - 1 ≠ 0 := by linarith
  have hpos : 0 < r - 1 := by linarith
  rw [geom_sum_eq hr.ne']
  calc
    (r ^ (J + 1) - 1) / (r - 1)
        ≤ r ^ (J + 1) / (r - 1) := by
          exact div_le_div_of_nonneg_right (by linarith) hpos.le
    _ = (r / (r - 1)) * r ^ J := by
          rw [pow_succ']
          ring

/-- Geometric sum over tree levels `t = b^j ≤ q` with positive exponent `δ > 0`. -/
theorem tree_level_geom_sum_le {b : ℝ} (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    {q : ℝ} {J : ℕ} (hJ : b ^ J ≤ q) :
    ∑ j ∈ Finset.range (J + 1), (b ^ j) ^ δ ≤ (b ^ δ / (b ^ δ - 1)) * q ^ δ := by
  have hb_pos : 0 < b := by linarith
  have hr : 1 < b ^ δ := Real.one_lt_rpow (by linarith : 1 < b) hδ
  have hrewrite : ∀ j : ℕ, (b ^ j) ^ δ = (b ^ δ) ^ j := by
    intro j
    rw [← Real.rpow_natCast b j, ← Real.rpow_mul hb_pos.le, ← Real.rpow_natCast (b ^ δ) j,
        ← Real.rpow_mul hb_pos.le]
    ring_nf
  simp_rw [hrewrite]
  calc
    ∑ j ∈ Finset.range (J + 1), (b ^ δ) ^ j
        ≤ (b ^ δ / (b ^ δ - 1)) * (b ^ δ) ^ J := geom_sum_le_const_mul_top hr J
    _ = (b ^ δ / (b ^ δ - 1)) * (b ^ J) ^ δ := by rw [← hrewrite J]
    _ ≤ (b ^ δ / (b ^ δ - 1)) * q ^ δ := by
          have hcoeff : 0 ≤ b ^ δ / (b ^ δ - 1) :=
            div_nonneg (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hJ hδ.le) hcoeff

/-- Core geometric collapse of Lemma 3.1 (equation (3.6)):
when `K(m) ≤ C_K * m^{γ/2}`, the level sum in (3.3) collapses to `C * q^{α/2}`
with no logarithmic loss. -/
theorem geometric_sum_collapse {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 2 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ) (J : ℕ), 1 ≤ q → b ^ J ≤ q →
      ∑ j ∈ Finset.range (J + 1),
        ((b ^ j) ^ (α d / 2) + (b ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + q))) *
          (2 * q / b ^ j) ^ (γ d / 2)
      ≤ C * q ^ (α d / 2) := by
  have ⟨hγ_pos, hγ_β, hβ_α⟩ := tree_exponents_order hd
  have hδ₁ : 0 < (α d - γ d) / 2 := by linarith
  have hδ₂ : 0 < (β d - γ d) / 2 := by linarith
  have hδ₃ : 0 < (α d - β d) / 2 := by linarith
  obtain ⟨Clog, hClog_pos, hClog⟩ := sqrt_log_two_add_le_const_rpow hδ₃
  set c₁ := b ^ ((α d - γ d) / 2) / (b ^ ((α d - γ d) / 2) - 1)
  set c₂ := b ^ ((β d - γ d) / 2) / (b ^ ((β d - γ d) / 2) - 1)
  set c₂q := (2 : ℝ) ^ (γ d / 2)
  have hc₁_pos : 0 < c₁ := by
    have : 1 < b ^ ((α d - γ d) / 2) := Real.one_lt_rpow (by linarith) hδ₁
    exact div_pos (by positivity) (by linarith)
  have hc₂_pos : 0 < c₂ := by
    have : 1 < b ^ ((β d - γ d) / 2) := Real.one_lt_rpow (by linarith) hδ₂
    exact div_pos (by positivity) (by linarith)
  refine ⟨c₂q * (c₁ + c₂ * Clog), by positivity, fun q J hq hJ => ?_⟩
  have hq_pos : 0 < q := by linarith
  have hterm : ∀ j ∈ Finset.range (J + 1),
      ((b ^ j) ^ (α d / 2) + (b ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + q))) *
        (2 * q / b ^ j) ^ (γ d / 2)
      = c₂q * q ^ (γ d / 2) *
          ((b ^ j) ^ ((α d - γ d) / 2) +
            Real.sqrt (Real.log (2 + q)) * (b ^ j) ^ ((β d - γ d) / 2)) := by
    intro j _
    have hbj_pos : 0 < b ^ j := by positivity
    have hsplit : (2 * q / b ^ j) ^ (γ d / 2) = c₂q * q ^ (γ d / 2) / (b ^ j) ^ (γ d / 2) := by
      rw [Real.div_rpow (by positivity) hbj_pos.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq_pos.le]
    have hp₁ : (b ^ j) ^ (α d / 2) / (b ^ j) ^ (γ d / 2) = (b ^ j) ^ ((α d - γ d) / 2) := by
      rw [← Real.rpow_sub hbj_pos]; ring_nf
    have hp₂ : (b ^ j) ^ (β d / 2) / (b ^ j) ^ (γ d / 2) = (b ^ j) ^ ((β d - γ d) / 2) := by
      rw [← Real.rpow_sub hbj_pos]; ring_nf
    rw [hsplit]
    calc
      ((b ^ j) ^ (α d / 2) + (b ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + q))) *
          (c₂q * q ^ (γ d / 2) / (b ^ j) ^ (γ d / 2))
          = c₂q * q ^ (γ d / 2) *
              ((b ^ j) ^ (α d / 2) / (b ^ j) ^ (γ d / 2) +
                Real.sqrt (Real.log (2 + q)) *
                  ((b ^ j) ^ (β d / 2) / (b ^ j) ^ (γ d / 2))) := by ring
      _ = c₂q * q ^ (γ d / 2) *
            ((b ^ j) ^ ((α d - γ d) / 2) +
              Real.sqrt (Real.log (2 + q)) * (b ^ j) ^ ((β d - γ d) / 2)) := by rw [hp₁, hp₂]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs₁ := tree_level_geom_sum_le hb hδ₁ hJ
  have hs₂ := tree_level_geom_sum_le hb hδ₂ hJ
  have hlog := hClog q hq
  have hsum_le :
      (∑ j ∈ Finset.range (J + 1), (b ^ j) ^ ((α d - γ d) / 2)) +
        Real.sqrt (Real.log (2 + q)) * ∑ j ∈ Finset.range (J + 1), (b ^ j) ^ ((β d - γ d) / 2)
      ≤ c₁ * q ^ ((α d - γ d) / 2) + (Clog * q ^ ((α d - β d) / 2)) * (c₂ * q ^ ((β d - γ d) / 2)) := by
    apply add_le_add hs₁
    exact mul_le_mul hlog hs₂ (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
  have hq_merge : q ^ ((α d - β d) / 2) * q ^ ((β d - γ d) / 2) = q ^ ((α d - γ d) / 2) := by
    rw [← Real.rpow_add hq_pos]; ring_nf
  have hq_final : q ^ (γ d / 2) * q ^ ((α d - γ d) / 2) = q ^ (α d / 2) := by
    rw [← Real.rpow_add hq_pos]; ring_nf
  calc
    c₂q * q ^ (γ d / 2) *
        ((∑ j ∈ Finset.range (J + 1), (b ^ j) ^ ((α d - γ d) / 2)) +
          Real.sqrt (Real.log (2 + q)) * ∑ j ∈ Finset.range (J + 1), (b ^ j) ^ ((β d - γ d) / 2))
        ≤ c₂q * q ^ (γ d / 2) *
            (c₁ * q ^ ((α d - γ d) / 2) +
              (Clog * q ^ ((α d - β d) / 2)) * (c₂ * q ^ ((β d - γ d) / 2))) := by
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = c₂q * (c₁ + c₂ * Clog) * (q ^ (γ d / 2) * q ^ ((α d - γ d) / 2)) := by
          calc
            c₂q * q ^ (γ d / 2) *
                (c₁ * q ^ ((α d - γ d) / 2) +
                  (Clog * q ^ ((α d - β d) / 2)) * (c₂ * q ^ ((β d - γ d) / 2)))
                = c₂q * q ^ (γ d / 2) *
                    (c₁ * q ^ ((α d - γ d) / 2) +
                      c₂ * Clog * (q ^ ((α d - β d) / 2) * q ^ ((β d - γ d) / 2))) := by ring
            _ = c₂q * q ^ (γ d / 2) *
                  (c₁ * q ^ ((α d - γ d) / 2) + c₂ * Clog * q ^ ((α d - γ d) / 2)) := by
                  rw [hq_merge]
            _ = c₂q * (c₁ + c₂ * Clog) * (q ^ (γ d / 2) * q ^ ((α d - γ d) / 2)) := by ring
    _ = c₂q * (c₁ + c₂ * Clog) * q ^ (α d / 2) := by rw [hq_final]

end

end R411
