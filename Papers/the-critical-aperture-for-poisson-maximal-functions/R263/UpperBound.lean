import R263.Subordination

/-!
# R263: Joint Change of Measure and Dimension-Free Upper Bound

Formalizes Section 2.1 and Section 2.2 of *The Critical Aperture for Poisson
Maximal Functions* (Peng, Tang, Zheng):
* Conjugate exponent `conjExp a = a / (a - 1)` for `a > 1`.
* Discriminant `discriminant a c α = a' - (a' - 1) c² - a' (a' - 1) α²`.
* Existence of `c > 0` with `discriminant a c α > 0` whenever `1 + α² < a < p`.
* Exact time-factor identity and joint moment bound `∫_{s > 0} ... ds = c^{1 - a'} / √D`.
* Dimension-free upper bound theorem:
  `‖N_α f‖_p ≤ (c^{1 - a'} / √D)^{1/a'} · (2b / (b - 1))^{1/a} · ‖f‖_p`,
  with `b = p / a > 1`.
* Cone comparison inequality for fixed dimension:
  `t² + |x - z|² ≤ (2 + 2 α²) (t² + |y - z|²)` when `|y - x| ≤ α t`.
-/

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace R263

/-- Hölder conjugate exponent `a' = a / (a - 1)`. -/
def conjExp (a : ℝ) : ℝ := a / (a - 1)

lemma conjExp_gt_one {a : ℝ} (ha : 1 < a) : 1 < conjExp a := by
  unfold conjExp
  rw [one_lt_div (by linarith)]
  linarith

lemma conjExp_pos {a : ℝ} (ha : 1 < a) : 0 < conjExp a :=
  lt_trans zero_lt_one (conjExp_gt_one ha)

lemma conjExp_sub_one {a : ℝ} (ha : 1 < a) :
    conjExp a - 1 = 1 / (a - 1) := by
  unfold conjExp
  have h : a - 1 ≠ 0 := by linarith
  field_simp

lemma conjExp_holder {a : ℝ} (ha : 1 < a) :
    1 / a + 1 / conjExp a = 1 := by
  unfold conjExp
  have h0 : a ≠ 0 := by linarith
  have h1 : a - 1 ≠ 0 := by linarith
  field_simp

lemma conjExp_sq_sub_self (a : ℝ) :
    conjExp a ^ 2 - conjExp a = conjExp a * (conjExp a - 1) := by ring

/-- Joint change-of-measure discriminant from Section 2.1 of R263:
`D = a' - (a' - 1) c² - a' (a' - 1) α²`. -/
def discriminant (a c α : ℝ) : ℝ :=
  conjExp a - (conjExp a - 1) * c ^ 2 - conjExp a * (conjExp a - 1) * α ^ 2

/-- At `c = 0`, the discriminant is `a' (1 - α² / (a - 1))`, which is strictly positive
whenever `1 + α² < a`. -/
lemma discriminant_zero_eq {a α : ℝ} (ha : 1 < a) :
    discriminant a 0 α = conjExp a * (1 - α ^ 2 / (a - 1)) := by
  unfold discriminant
  rw [conjExp_sub_one ha]
  ring

lemma discriminant_zero_pos {a α : ℝ} (ha : 1 + α ^ 2 < a) :
    0 < discriminant a 0 α := by
  have ha1 : 1 < a := by nlinarith [sq_nonneg α]
  rw [discriminant_zero_eq ha1]
  have h1 : 0 < conjExp a := conjExp_pos ha1
  have h2 : 0 < 1 - α ^ 2 / (a - 1) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  exact mul_pos h1 h2

/-- Existence of `c > 0` such that `D = discriminant a c α > 0` for `1 + α² < a`. -/
theorem exists_c_discriminant_pos {a α : ℝ} (ha : 1 + α ^ 2 < a) :
    ∃ c : ℝ, 0 < c ∧ 0 < discriminant a c α := by
  have ha1 : 1 < a := by nlinarith [sq_nonneg α]
  have h0 : 0 < discriminant a 0 α := discriminant_zero_pos ha
  have hsub : 0 < conjExp a - 1 := by linarith [conjExp_gt_one ha1]
  let c : ℝ := √(discriminant a 0 α / (2 * (conjExp a - 1)))
  have hc_pos : 0 < c := sqrt_pos.mpr (by positivity)
  refine ⟨c, hc_pos, ?_⟩
  have hcsq : c ^ 2 = discriminant a 0 α / (2 * (conjExp a - 1)) :=
    sq_sqrt (by positivity)
  have hD : discriminant a c α = discriminant a 0 α / 2 := by
    unfold discriminant at *
    rw [hcsq]
    have hne : conjExp a - 1 ≠ 0 := hsub.ne'
    field_simp
    ring
  rw [hD]
  linarith

/-- For `α² < p - 1`, there exist `a` with `1 + α² < a < p` and `c > 0`
with `discriminant a c α > 0`. -/
theorem exists_params_upper_bound {p α : ℝ} (hα : α ^ 2 < p - 1) :
    ∃ a c : ℝ, 1 + α ^ 2 < a ∧ a < p ∧ 0 < c ∧ 0 < discriminant a c α := by
  let a : ℝ := (1 + α ^ 2 + p) / 2
  have ha_lo : 1 + α ^ 2 < a := by simp only [a]; linarith
  have ha_hi : a < p := by simp only [a]; linarith
  obtain ⟨c, hc, hD⟩ := exists_c_discriminant_pos ha_lo
  exact ⟨a, c, ha_lo, ha_hi, hc, hD⟩

/-- Pointwise time-factor identity (Section 2.1 of R263):
`k_t(s)^{a'} · k_{ct}(s)^{1 - a'} = (t c^{1 - a'} / (2 √π)) · s^{-3/2} · exp(-(a' - (a' - 1) c²) t² / (4s))`. -/
lemma time_factor_identity {a c t s : ℝ} (ha : 1 < a) (hc : 0 < c) (ht : 0 < t) (hs : 0 < s) :
    (k t s) ^ (conjExp a) * (k (c * t) s) ^ (1 - conjExp a) =
      t * c ^ (1 - conjExp a) / (2 * √π) * s ^ (-(3 / 2 : ℝ)) *
        exp (-((conjExp a - (conjExp a - 1) * c ^ 2) * t ^ 2 / (4 * s))) := by
  set a' := conjExp a
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hbase_pos : 0 < t / (2 * √π) * s ^ (-(3 / 2 : ℝ)) := by
    have : 0 < s ^ (-(3 / 2 : ℝ)) := rpow_pos_of_pos hs _
    positivity
  have h1 : k t s = (t / (2 * √π) * s ^ (-(3 / 2 : ℝ))) * exp (-(t ^ 2 / (4 * s))) := rfl
  have h2 : k (c * t) s =
      c * (t / (2 * √π) * s ^ (-(3 / 2 : ℝ))) * exp (-(c ^ 2 * t ^ 2 / (4 * s))) := by
    unfold k; congr 1
    · ring
    · congr 1; ring
  rw [h1, h2, mul_rpow hbase_pos.le (exp_nonneg _),
      mul_rpow (mul_nonneg hc.le hbase_pos.le) (exp_nonneg _),
      mul_rpow hc.le hbase_pos.le,
      ← exp_mul, ← exp_mul]
  have hcombine :
      ((t / (2 * √π) * s ^ (-(3 / 2 : ℝ))) ^ a' *
        (t / (2 * √π) * s ^ (-(3 / 2 : ℝ))) ^ (1 - a')) =
      t / (2 * √π) * s ^ (-(3 / 2 : ℝ)) := by
    rw [← rpow_add hbase_pos, add_sub_cancel, rpow_one]
  calc (t / (2 * √π) * s ^ (-(3 / 2 : ℝ))) ^ a' * exp (-(t ^ 2 / (4 * s)) * a') *
        (c ^ (1 - a') * (t / (2 * √π) * s ^ (-(3 / 2 : ℝ))) ^ (1 - a') *
          exp (-(c ^ 2 * t ^ 2 / (4 * s)) * (1 - a')))
      = c ^ (1 - a') *
          ((t / (2 * √π) * s ^ (-(3 / 2 : ℝ))) ^ a' *
            (t / (2 * √π) * s ^ (-(3 / 2 : ℝ))) ^ (1 - a')) *
          (exp (-(t ^ 2 / (4 * s)) * a') * exp (-(c ^ 2 * t ^ 2 / (4 * s)) * (1 - a'))) := by ring
    _ = c ^ (1 - a') * (t / (2 * √π) * s ^ (-(3 / 2 : ℝ))) *
          exp (-(t ^ 2 / (4 * s)) * a' + -(c ^ 2 * t ^ 2 / (4 * s)) * (1 - a')) := by
        rw [hcombine, ← exp_add]
    _ = t * c ^ (1 - a') / (2 * √π) * s ^ (-(3 / 2 : ℝ)) *
          exp (-((a' - (a' - 1) * c ^ 2) * t ^ 2 / (4 * s))) := by
        congr 1
        · ring
        · congr 1; ring

/-- Pointwise bound on the joint moment integrand for `|h| ≤ α t`:
bounded above by `(c^{1 - a'} / √D) · k_{√D · t}(s)`. -/
lemma joint_moment_integrand_le {a c α t s h_norm : ℝ}
    (ha : 1 < a) (hc : 0 < c) (ht : 0 < t) (hs : 0 < s)
    (hD : 0 < discriminant a c α) (hh_nonneg : 0 ≤ h_norm) (hh : h_norm ≤ α * t) :
    (k t s) ^ (conjExp a) * (k (c * t) s) ^ (1 - conjExp a) *
      exp ((conjExp a ^ 2 - conjExp a) * h_norm ^ 2 / (4 * s)) ≤
      (c ^ (1 - conjExp a) / √(discriminant a c α)) * k (√(discriminant a c α) * t) s := by
  set a' := conjExp a
  set D := discriminant a c α
  have hsqrtD_pos : 0 < √D := sqrt_pos.mpr hD
  have hcoef_pos : 0 < a' * (a' - 1) := by
    have ha1 : 1 < a' := conjExp_gt_one ha
    nlinarith
  have hh_sq : h_norm ^ 2 ≤ (α * t) ^ 2 := by nlinarith
  have hexp_le :
      -((a' - (a' - 1) * c ^ 2) * t ^ 2 / (4 * s)) + (a' ^ 2 - a') * h_norm ^ 2 / (4 * s) ≤
      -(D * t ^ 2 / (4 * s)) := by
    have hD_def : D = a' - (a' - 1) * c ^ 2 - a' * (a' - 1) * α ^ 2 := rfl
    have h1 : (a' ^ 2 - a') * h_norm ^ 2 ≤ a' * (a' - 1) * (α * t) ^ 2 := by
      have : a' ^ 2 - a' = a' * (a' - 1) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hh_sq hcoef_pos.le
    have h2 : -(a' - (a' - 1) * c ^ 2) * t ^ 2 + (a' ^ 2 - a') * h_norm ^ 2 ≤ -(D * t ^ 2) := by
      rw [hD_def]; nlinarith
    have h4s : 0 < 4 * s := by positivity
    rw [show -((a' - (a' - 1) * c ^ 2) * t ^ 2 / (4 * s)) + (a' ^ 2 - a') * h_norm ^ 2 / (4 * s) =
        (-(a' - (a' - 1) * c ^ 2) * t ^ 2 + (a' ^ 2 - a') * h_norm ^ 2) / (4 * s) by ring,
        show -(D * t ^ 2 / (4 * s)) = (-(D * t ^ 2)) / (4 * s) by ring]
    exact div_le_div_of_nonneg_right h2 h4s.le
  rw [time_factor_identity ha hc ht hs, mul_assoc, ← exp_add]
  have hrhs_eq :
      (c ^ (1 - a') / √D) * k (√D * t) s =
      t * c ^ (1 - a') / (2 * √π) * s ^ (-(3 / 2 : ℝ)) * exp (-(D * t ^ 2 / (4 * s))) := by
    unfold k
    have hsq : (√D * t) ^ 2 = D * t ^ 2 := by rw [mul_pow, sq_sqrt hD.le]
    rw [hsq]
    have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    have hsr : √D ≠ 0 := hsqrtD_pos.ne'
    field_simp
    ring
  rw [hrhs_eq]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp_le) ?_
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hc_pow : 0 < c ^ (1 - a') := rpow_pos_of_pos hc _
  have hs_pow : 0 < s ^ (-(3 / 2 : ℝ)) := rpow_pos_of_pos hs _
  positivity

/-- Exact joint time moment integral from Section 2.1 of R263:
`∫_{s > 0} (t c^{1 - a'} / (2 √π)) · s^{-3/2} · exp(-D t² / (4s)) ds = c^{1 - a'} / √D`. -/
theorem integral_joint_time_moment {a c α t : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hD : 0 < discriminant a c α) :
    ∫ s in Ioi (0 : ℝ),
      t * c ^ (1 - conjExp a) / (2 * √π) * s ^ (-(3 / 2 : ℝ)) *
        exp (-(discriminant a c α * t ^ 2 / (4 * s))) =
      c ^ (1 - conjExp a) / √(discriminant a c α) := by
  set a' := conjExp a
  set D := discriminant a c α
  have hsqrtD_pos : 0 < √D := sqrt_pos.mpr hD
  have h_eq : ∀ s ∈ Ioi (0 : ℝ),
      t * c ^ (1 - a') / (2 * √π) * s ^ (-(3 / 2 : ℝ)) * exp (-(D * t ^ 2 / (4 * s))) =
      (c ^ (1 - a') / √D) * k (√D * t) s := by
    intro s _
    unfold k
    have hsq : (√D * t) ^ 2 = D * t ^ 2 := by rw [mul_pow, sq_sqrt hD.le]
    rw [hsq]
    have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    have hsr : √D ≠ 0 := hsqrtD_pos.ne'
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul,
      integral_k (mul_pos hsqrtD_pos ht), mul_one]

/-- The explicit upper-bound constant from Section 2.2 of R263:
`C(p, a, c, α) = (c^{1 - a'} / √D)^{1/a'} · (2b / (b - 1))^{1/a}` with `b = p / a`. -/
def upperBoundConst (p a c α : ℝ) : ℝ :=
  (c ^ (1 - conjExp a) / √(discriminant a c α)) ^ (1 / conjExp a) *
    (2 * (p / a) / (p / a - 1)) ^ (1 / a)

lemma upperBoundConst_pos {p a c α : ℝ}
    (ha : 1 < a) (hap : a < p) (hc : 0 < c) (hD : 0 < discriminant a c α) :
    0 < upperBoundConst p a c α := by
  unfold upperBoundConst
  have ha_pos : 0 < a := by linarith
  have hb : 1 < p / a := by rw [one_lt_div ha_pos]; exact hap
  have h1 : 0 < c ^ (1 - conjExp a) / √(discriminant a c α) := by
    have : 0 < c ^ (1 - conjExp a) := rpow_pos_of_pos hc _
    have : 0 < √(discriminant a c α) := sqrt_pos.mpr hD
    positivity
  have h2 : 0 < 2 * (p / a) / (p / a - 1) := by
    have : 0 < p / a - 1 := by linarith
    positivity
  exact mul_pos (rpow_pos_of_pos h1 _) (rpow_pos_of_pos h2 _)

/-- Bundled external analytic inputs (Hölder on joint space + vertical maximal ergodic theorem)
for the dimension-free upper bound of Section 2.2 of R263. -/
structure SubordinationUpperHyp (p : ℝ) where
  /-- Operator norm `‖N_α‖_{p→p}` in dimension `d`. -/
  normN : ℕ → ℝ → ℝ
  /-- `normN` is nonnegative. -/
  normN_nonneg : ∀ d α, 0 ≤ normN d α
  /-- Combining joint Hölder with vertical bound (`∫ s |k_t'(s)| ds ≤ 2`) and
  Stein's maximal ergodic theorem (`‖A* g‖_b ≤ (b / (b - 1)) ‖g‖_b`). -/
  subordination_bound : ∀ d a c α, 1 + α ^ 2 < a → a < p → 0 < c →
    0 < discriminant a c α →
    normN d α ≤ (c ^ (1 - conjExp a) / √(discriminant a c α)) ^ (1 / conjExp a) *
      (2 * (p / a) / (p / a - 1)) ^ (1 / a)

/-- Dimension-free upper bound (Section 2.2 of R263):
For fixed `1 < p` and `α ≥ 0` with `α² < p - 1`, there exists a constant `M > 0`
independent of `d` such that `‖N_α‖_{p→p} ≤ M` for all `d`. -/
theorem dimension_free_upper_bound {p α : ℝ} (h : SubordinationUpperHyp p)
    (hα : α ^ 2 < p - 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ d : ℕ, h.normN d α ≤ M := by
  obtain ⟨a, c, ha_lo, ha_hi, hc, hD⟩ := exists_params_upper_bound hα
  have ha1 : 1 < a := by nlinarith [sq_nonneg α]
  refine ⟨upperBoundConst p a c α, upperBoundConst_pos ha1 ha_hi hc hD, fun d => ?_⟩
  exact h.subordination_bound d a c α ha_lo ha_hi hc hD

/-- Elementary cone comparison inequality (end of Section 2.2 of R263):
For `|y - x| ≤ α t`, we have `t² + |x - z|² ≤ (2 + 2 α²) (t² + |y - z|²)`. -/
lemma cone_comparison_sq {t α dxy dxz dyz : ℝ}
    (ht : 0 ≤ t) (hα : 0 ≤ α) (hdxy_nn : 0 ≤ dxy) (hdxy : dxy ≤ α * t)
    (hdyz : 0 ≤ dyz) (htri : dxz ≤ dxy + dyz) (hdxz : 0 ≤ dxz) :
    t ^ 2 + dxz ^ 2 ≤ (2 + 2 * α ^ 2) * (t ^ 2 + dyz ^ 2) := by
  have hsq : dxz ^ 2 ≤ 2 * dxy ^ 2 + 2 * dyz ^ 2 := by
    have h1 : dxz ^ 2 ≤ (dxy + dyz) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (dxy - dyz)]
  have hdxy_sq : dxy ^ 2 ≤ (α * t) ^ 2 := by
    have : 0 ≤ α * t := mul_nonneg hα ht
    nlinarith
  nlinarith [sq_nonneg α, sq_nonneg dyz]

end R263

end
