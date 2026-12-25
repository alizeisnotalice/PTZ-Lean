import Mathlib

/-!
# R363 — Section 2: Overlap in one coordinate

For positive half-widths `s, r > 0`, we define the one-dimensional overlap average
`h s r x = |[-s, s] ∩ [x - r, x + r]| / (2 * r)`, its plateau height
`b s r = min 1 (s / r)`, its normalized overlap `m s r x = h s r x / b s r`,
its slope indicator `B s r x`, and its slope probability `p s r = min s r / max s r`.

We prove:
- exact piecewise formulas for `h` and `m`,
- normalization `∫ x, h s r x = 2 * s`,
- slope mass `∫ x, (if B s r x then h s r x / (2 * s) else 0) = p s r`,
- exact one-dimensional law of `-log m` under `h(x) dx / (2 * s)`:
  `∫ x, φ (-Real.log (m s r x)) * (h s r x / (2 * s))`
  `= (1 - p s r) * φ 0 + p s r * ∫ v in Set.Ioi 0, φ v * (2 * Real.exp (-2 * v))`.
-/

namespace R363

open MeasureTheory Set Real

noncomputable section

/-- One-dimensional overlap length `|[-s, s] ∩ [x - r, x + r]|`. -/
def overlapLen (s r x : ℝ) : ℝ :=
  max 0 (min s (x + r) - max (-s) (x - r))

/-- One-dimensional normalized box average `h(x) = |[-s, s] ∩ [x - r, x + r]| / (2r)`. -/
def hFun (s r x : ℝ) : ℝ :=
  overlapLen s r x / (2 * r)

/-- Plateau height `b = min(1, s / r)`. -/
def bFun (s r : ℝ) : ℝ :=
  min 1 (s / r)

/-- Normalized overlap `m = h / b`. -/
def mFun (s r x : ℝ) : ℝ :=
  hFun s r x / bFun s r

/-- Sloping region condition `|s - r| < |x| < s + r`. -/
def isSloping (s r x : ℝ) : Prop :=
  |s - r| < |x| ∧ |x| < s + r

instance (s r x : ℝ) : Decidable (isSloping s r x) := by
  unfold isSloping; infer_instance

/-- Sloping indicator `B(x) ∈ {0, 1}`. -/
def BFun (s r x : ℝ) : ℝ :=
  if isSloping s r x then 1 else 0

/-- Slope probability `p = min(s, r) / max(s, r)`. -/
def pFun (s r : ℝ) : ℝ :=
  min s r / max s r

/-- Coordinate offset `log⁺(r / s) = max(0, log(r / s))`. -/
def tCoord (s r : ℝ) : ℝ :=
  max 0 (Real.log (r / s))

lemma bFun_pos {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 0 < bFun s r := by
  unfold bFun
  exact lt_min zero_lt_one (div_pos hs hr)

lemma bFun_le_one (s r : ℝ) : bFun s r ≤ 1 := min_le_left _ _

lemma bFun_eq_min_div {s r : ℝ} (hr : 0 < r) :
    bFun s r = min s r / r := by
  unfold bFun
  rw [← div_self hr.ne', ← min_div_div_right hr.le, min_comm]

lemma pFun_pos {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 0 < pFun s r := by
  unfold pFun
  exact div_pos (lt_min hs hr) (lt_max_of_lt_left hs)

lemma pFun_le_one {s r : ℝ} (hs : 0 < s) : pFun s r ≤ 1 := by
  unfold pFun
  rw [div_le_one (lt_max_of_lt_left hs)]
  exact min_le_max

lemma pFun_eq_b_mul_min_div {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    pFun s r = bFun s r * min s r / s := by
  unfold pFun bFun
  by_cases h : s ≤ r
  · rw [min_eq_left h, max_eq_right h, min_eq_right (by exact (div_le_one hr).mpr h)]
    field_simp; ring
  · push_neg at h
    rw [min_eq_right h.le, max_eq_left h.le, min_eq_left (by exact (one_le_div hr).mpr h.le)]
    field_simp

lemma neg_log_bFun {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    -Real.log (bFun s r) = tCoord s r := by
  unfold bFun tCoord
  by_cases h : s ≤ r
  · have h1 : s / r ≤ 1 := (div_le_one hr).mpr h
    have h2 : 0 ≤ Real.log (r / s) := Real.log_nonneg ((one_le_div hs).mpr h)
    rw [min_eq_right h1, max_eq_right h2, ← Real.log_inv, inv_div]
  · push_neg at h
    have h1 : 1 ≤ s / r := (one_le_div hr).mpr h.le
    have h2 : Real.log (r / s) ≤ 0 := Real.log_nonpos (div_pos hr hs).le ((div_le_one hs).mpr h.le)
    rw [min_eq_left h1, max_eq_left h2, Real.log_one, neg_zero]

lemma exp_neg_tCoord {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Real.exp (-tCoord s r) = bFun s r := by
  rw [← neg_log_bFun hs hr, neg_neg, Real.exp_log (bFun_pos hs hr)]

/-- Core identity for the overlap length in terms of `|x|`. -/
lemma overlapLen_eq_min (s r x : ℝ) :
    overlapLen s r x = max 0 (min (2 * min s r) (s + r - |x|)) := by
  unfold overlapLen
  congr 1
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rcases le_total s r with hsr | hrs
    · rw [min_eq_left hsr]
      rcases le_total x (r - s) with h1 | h1
      · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]
        ring
      · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
        ring
    · rw [min_eq_right hrs]
      rcases le_total x (s - r) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]
        ring
      · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
        ring
  · rw [abs_of_neg hx]
    rcases le_total s r with hsr | hrs
    · rw [min_eq_left hsr]
      rcases le_total (-x) (r - s) with h1 | h1
      · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]
        ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]
        ring
    · rw [min_eq_right hrs]
      rcases le_total (-x) (s - r) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]
        ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]
        ring

lemma overlapLen_nonneg (s r x : ℝ) : 0 ≤ overlapLen s r x := le_max_left _ _

lemma hFun_nonneg {s r x : ℝ} (hr : 0 < r) : 0 ≤ hFun s r x :=
  div_nonneg (overlapLen_nonneg s r x) (by linarith)

lemma hFun_eq_b_mul_m {s r x : ℝ} (hs : 0 < s) (hr : 0 < r) :
    hFun s r x = bFun s r * mFun s r x := by
  unfold mFun
  exact (mul_div_cancel₀ _ (bFun_pos hs hr).ne').symm

/-- Exact piecewise formula for `m(s, r, x)`. -/
lemma mFun_eq_one_of_le {s r x : ℝ} (hs : 0 < s) (hr : 0 < r) (hx : |x| ≤ |s - r|) :
    mFun s r x = 1 := by
  have hb : bFun s r = min s r / r := bFun_eq_min_div hr
  have hmin_pos : 0 < min s r := lt_min hs hr
  have hsr_sum : |s - r| + 2 * min s r = s + r := by
    rcases le_total s r with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  have hlen : overlapLen s r x = 2 * min s r := by
    rw [overlapLen_eq_min, min_eq_left (by linarith), max_eq_right (by linarith)]
  unfold mFun hFun
  rw [hlen, hb]
  field_simp [hr.ne', hmin_pos.ne']; ring

lemma mFun_eq_slope {s r x : ℝ} (hs : 0 < s) (hr : 0 < r) (hx : isSloping s r x) :
    mFun s r x = (s + r - |x|) / (2 * min s r) := by
  have hb : bFun s r = min s r / r := bFun_eq_min_div hr
  have hmin_pos : 0 < min s r := lt_min hs hr
  have hsr_sum : |s - r| + 2 * min s r = s + r := by
    rcases le_total s r with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  have hlen : overlapLen s r x = s + r - |x| := by
    rw [overlapLen_eq_min, min_eq_right (by linarith [hx.1]), max_eq_right (by linarith [hx.2])]
  unfold mFun hFun
  rw [hlen, hb]
  field_simp [hr.ne', hmin_pos.ne']; ring

lemma mFun_eq_zero_of_ge {s r x : ℝ} (hx : s + r ≤ |x|) :
    mFun s r x = 0 := by
  have hlen : overlapLen s r x = 0 := by
    rw [overlapLen_eq_min, max_eq_left]
    exact min_le_of_right_le (by linarith)
  unfold mFun hFun
  rw [hlen, zero_div, zero_div]

lemma mFun_pos_iff {s r x : ℝ} (hs : 0 < s) (hr : 0 < r) :
    0 < mFun s r x ↔ |x| < s + r := by
  constructor
  · intro hm
    by_contra h
    push_neg at h
    rw [mFun_eq_zero_of_ge h] at hm
    exact lt_irrefl 0 hm
  · intro hx
    by_cases h1 : |x| ≤ |s - r|
    · rw [mFun_eq_one_of_le hs hr h1]; exact zero_lt_one
    · push_neg at h1
      rw [mFun_eq_slope hs hr ⟨h1, hx⟩]
      exact div_pos (by linarith) (by linarith [lt_min hs hr])

lemma hFun_pos_iff {s r x : ℝ} (hs : 0 < s) (hr : 0 < r) :
    0 < hFun s r x ↔ |x| < s + r := by
  rw [hFun_eq_b_mul_m hs hr, mul_pos_iff_of_pos_left (bFun_pos hs hr), mFun_pos_iff hs hr]

lemma mFun_le_one {s r x : ℝ} (hs : 0 < s) (hr : 0 < r) : mFun s r x ≤ 1 := by
  by_cases h1 : |x| ≤ |s - r|
  · rw [mFun_eq_one_of_le hs hr h1]
  · push_neg at h1
    by_cases h2 : |x| < s + r
    · rw [mFun_eq_slope hs hr ⟨h1, h2⟩, div_le_one (by linarith [lt_min hs hr])]
      rcases le_total s r with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h1; rw [min_eq_left h]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1; rw [min_eq_right h]; linarith
    · push_neg at h2
      rw [mFun_eq_zero_of_ge h2]
      exact zero_le_one

lemma mFun_nonneg {s r x : ℝ} (hs : 0 < s) (hr : 0 < r) : 0 ≤ mFun s r x :=
  div_nonneg (hFun_nonneg hr) (bFun_pos hs hr).le

lemma mFun_even (s r x : ℝ) : mFun s r (-x) = mFun s r x := by
  unfold mFun hFun
  rw [overlapLen_eq_min, overlapLen_eq_min, abs_neg]

lemma hFun_even (s r x : ℝ) : hFun s r (-x) = hFun s r x := by
  unfold hFun
  rw [overlapLen_eq_min, overlapLen_eq_min, abs_neg]

lemma hFun_le_bFun {s r x : ℝ} (hs : 0 < s) (hr : 0 < r) : hFun s r x ≤ bFun s r := by
  rw [hFun_eq_b_mul_m hs hr]
  exact mul_le_of_le_one_right (bFun_pos hs hr).le (mFun_le_one hs hr)

lemma hFun_le_one {s r x : ℝ} (hs : 0 < s) (hr : 0 < r) : hFun s r x ≤ 1 :=
  (hFun_le_bFun hs hr).trans (bFun_le_one s r)

lemma hFun_eq_zero_of_ge {s r x : ℝ} (hs : 0 < s) (hr : 0 < r) (hx : s + r ≤ |x|) :
    hFun s r x = 0 := by
  rw [hFun_eq_b_mul_m hs hr, mFun_eq_zero_of_ge hx, mul_zero]

lemma continuous_hFun (s r : ℝ) : Continuous (hFun s r) := by
  unfold hFun overlapLen
  fun_prop

lemma continuous_mFun (s r : ℝ) : Continuous (mFun s r) := by
  unfold mFun
  exact (continuous_hFun s r).div_const _

lemma BFun_eq_zero_of_plateau {s r x : ℝ} (hx : |x| ≤ |s - r|) : BFun s r x = 0 := by
  unfold BFun isSloping
  simp [not_lt.mpr hx]

lemma BFun_eq_one_of_slope {s r x : ℝ} (hx : isSloping s r x) : BFun s r x = 1 := by
  unfold BFun
  simp [hx]

lemma BFun_eq_zero_of_ge {s r x : ℝ} (hx : s + r ≤ |x|) : BFun s r x = 0 := by
  unfold BFun isSloping
  simp [not_lt.mpr hx]

lemma BFun_nonneg (s r x : ℝ) : 0 ≤ BFun s r x := by
  unfold BFun; split_ifs <;> norm_num

lemma BFun_le_one (s r x : ℝ) : BFun s r x ≤ 1 := by
  unfold BFun; split_ifs <;> norm_num

/-- Integrability of `hFun s r` (continuous with compact support in `[-(s+r), s+r]`). -/
lemma integrable_hFun {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : Integrable (hFun s r) := by
  have hcs : HasCompactSupport (hFun s r) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(s + r)) (b := s + r))
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx
    by_contra hnot
    apply hx
    apply hFun_eq_zero_of_ge hs hr
    simp only [mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact (continuous_hFun s r).integrable_of_hasCompactSupport hcs

/-- The 1D overlap normalization identity (Section 2): `∫ x, h(s, r, x) dx = 2 * s`. -/
lemma integral_hFun {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫ x : ℝ, hFun s r x = 2 * s := by
  have hmin_pos : 0 < min s r := lt_min hs hr
  have hsr_sum : |s - r| + 2 * min s r = s + r := by
    rcases le_total s r with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  set a := |s - r| with ha_def
  set c := s + r with hc_def
  have ha_nn : 0 ≤ a := abs_nonneg _
  have hac : a < c := by linarith
  have heven : ∫ x : ℝ, hFun s r x = 2 * ∫ x in Ioi (0 : ℝ), hFun s r x := by
    rw [← integral_add_compl measurableSet_Ioi (integrable_hFun hs hr)]
    have hcomp : ∫ x in (Ioi (0 : ℝ))ᶜ, hFun s r x = ∫ x in Ioi (0 : ℝ), hFun s r x := by
      have h1 : (Ioi (0 : ℝ))ᶜ = Iic 0 := compl_Ioi
      rw [h1, show (0 : ℝ) = -0 by ring, ← integral_comp_neg_Ioi]
      simp_rw [hFun_even, neg_zero]
    rw [hcomp]; ring
  rw [heven]
  have hsplit : ∫ x in Ioi (0 : ℝ), hFun s r x =
      (∫ x in Ioc 0 a, hFun s r x) + (∫ x in Ioc a c, hFun s r x) := by
    have hzero : ∫ x in Ioi c, hFun s r x = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact hFun_eq_zero_of_ge hs hr (by rw [abs_of_pos (by linarith [mem_Ioi.mp hx])]; exact (mem_Ioi.mp hx).le)
    have hIoi : Ioi (0 : ℝ) = Ioc 0 c ∪ Ioi c := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hdisj1 : Disjoint (Ioc (0 : ℝ) c) (Ioi c) := Ioc_disjoint_Ioi le_rfl
    have hIoc : Ioc (0 : ℝ) c = Ioc 0 a ∪ Ioc a c := (Ioc_union_Ioc_eq_Ioc ha_nn hac.le).symm
    have hdisj2 : Disjoint (Ioc (0 : ℝ) a) (Ioc a c) := Ioc_disjoint_Ioc_of_le le_rfl
    rw [hIoi, setIntegral_union hdisj1 measurableSet_Ioi (integrable_hFun hs hr).integrableOn
      (integrable_hFun hs hr).integrableOn, hzero, add_zero]
    rw [hIoc, setIntegral_union hdisj2 measurableSet_Ioc (integrable_hFun hs hr).integrableOn
      (integrable_hFun hs hr).integrableOn]
  rw [hsplit]
  have hI1 : ∫ x in Ioc 0 a, hFun s r x = a * bFun s r := by
    have hcongr : ∀ x ∈ Ioc 0 a, hFun s r x = bFun s r := by
      intro x hx
      rw [hFun_eq_b_mul_m hs hr, mFun_eq_one_of_le hs hr (by rw [abs_of_pos hx.1]; exact hx.2), mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le ha_nn, sub_zero]
  have hI2 : ∫ x in Ioc a c, hFun s r x = min s r * bFun s r := by
    have hcongr : ∀ x ∈ Ioc a c, hFun s r x = bFun s r * ((c - x) / (2 * min s r)) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_le_of_lt ha_nn hx.1
      by_cases hxc : x < c
      · rw [hFun_eq_b_mul_m hs hr, mFun_eq_slope hs hr]
        · rw [abs_of_pos hx_pos]
        · exact ⟨by rw [abs_of_pos hx_pos]; exact hx.1,
                 by rw [abs_of_pos hx_pos]; exact hxc⟩
      · have : x = c := le_antisymm hx.2 (not_lt.mp hxc)
        subst this
        rw [hFun_eq_zero_of_ge hs hr (by rw [abs_of_pos hx_pos])]
        simp
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    rw [← intervalIntegral.integral_of_le hac.le]
    have hlin : ∫ x in a..c, bFun s r * ((c - x) / (2 * min s r)) =
        (bFun s r / (2 * min s r)) * ∫ x in a..c, (c - x) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    rw [hlin, intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
    have hcalc : (c - a) * c - (c ^ 2 - a ^ 2) / 2 = (c - a) ^ 2 / 2 := by ring
    rw [hcalc]
    have hca : c - a = 2 * min s r := by linarith
    rw [hca]
    field_simp [hmin_pos.ne']
    ring
  rw [hI1, hI2, bFun_eq_min_div hr]
  have h1 : 2 * (a * (min s r / r) + min s r * (min s r / r)) =
      (a + min s r) * 2 * min s r / r := by ring
  rw [h1]
  have h2 : (a + min s r) * 2 = 2 * max s r := by
    rcases le_total s r with h | h
    · rw [ha_def, abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h, max_eq_right h]; ring
    · rw [ha_def, abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h, max_eq_left h]; ring
  rw [h2]
  have hmm : max s r * min s r = s * r := max_mul_min s r
  calc
    2 * max s r * min s r / r = 2 * (max s r * min s r) / r := by ring
    _ = 2 * (s * r) / r := by rw [hmm]
    _ = 2 * s := by field_simp [hr.ne']; ring

/-- Exact change-of-variables law for a single coordinate under `h(x) dx / (2s)`:
for any continuous bounded (or integrable) function `φ : ℝ → ℝ`,
`∫ x, φ(-log m(x)) * (h(x) / (2s)) = (1 - p) * φ(0) + p * ∫ v in Ioi 0, φ(v) * (2 e^{-2v})`. -/
lemma integral_coord_law {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : ∃ C, ∀ u, |φ u| ≤ C) :
    ∫ x : ℝ, φ (-Real.log (mFun s r x)) * (hFun s r x / (2 * s)) =
      (1 - pFun s r) * φ 0 +
        pFun s r * ∫ v in Ioi (0 : ℝ), φ v * (2 * Real.exp (-2 * v)) := by
  have hmin_pos : 0 < min s r := lt_min hs hr
  have hsr_sum : |s - r| + 2 * min s r = s + r := by
    rcases le_total s r with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  set a := |s - r| with ha_def
  set c := s + r with hc_def
  have ha_nn : 0 ≤ a := abs_nonneg _
  have hac : a < c := by linarith
  obtain ⟨C, hC⟩ := hφ_bdd
  have hC_nn : 0 ≤ C := (abs_nonneg (φ 0)).trans (hC 0)
  set F : ℝ → ℝ := fun x => φ (-Real.log (mFun s r x)) * (hFun s r x / (2 * s))
  have hF_even : ∀ x, F (-x) = F x := by
    intro x; simp only [F, mFun_even, hFun_even]
  have hF_int : Integrable F := by
    have hdom : Integrable (fun x => C * (hFun s r x / (2 * s))) :=
      ((integrable_hFun hs hr).div_const (2 * s)).const_mul C
    refine hdom.mono' ?_ (ae_of_all _ fun x => ?_)
    · have hm_meas : Measurable (mFun s r) := (continuous_mFun s r).measurable
      have hh_meas : Measurable (hFun s r) := (continuous_hFun s r).measurable
      exact ((hφ_cont.measurable.comp (hm_meas.log.neg)).mul (hh_meas.div_const _)).aestronglyMeasurable
    · simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hFun_nonneg hr) (by linarith : (0 : ℝ) ≤ 2 * s))]
      exact mul_le_mul_of_nonneg_right (hC _) (div_nonneg (hFun_nonneg hr) (by linarith : (0 : ℝ) ≤ 2 * s))
  have heven : ∫ x : ℝ, F x = 2 * ∫ x in Ioi (0 : ℝ), F x := by
    rw [← integral_add_compl measurableSet_Ioi hF_int]
    have hcomp : ∫ x in (Ioi (0 : ℝ))ᶜ, F x = ∫ x in Ioi (0 : ℝ), F x := by
      rw [compl_Ioi, show (0 : ℝ) = -0 by ring, ← integral_comp_neg_Ioi]
      simp_rw [hF_even, neg_zero]
    rw [hcomp]; ring
  rw [heven]
  have hsplit : ∫ x in Ioi (0 : ℝ), F x =
      (∫ x in Ioc 0 a, F x) + (∫ x in Ioc a c, F x) := by
    have hzero : ∫ x in Ioi c, F x = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      simp only [F]
      rw [hFun_eq_zero_of_ge hs hr (by rw [abs_of_pos (by linarith [mem_Ioi.mp hx])]; exact (mem_Ioi.mp hx).le)]
      simp
    have hIoi : Ioi (0 : ℝ) = Ioc 0 c ∪ Ioi c := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hIoc : Ioc (0 : ℝ) c = Ioc 0 a ∪ Ioc a c := (Ioc_union_Ioc_eq_Ioc ha_nn hac.le).symm
    rw [hIoi, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hF_int.integrableOn hF_int.integrableOn,
      hzero, add_zero, hIoc,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hF_int.integrableOn hF_int.integrableOn]
  rw [hsplit, mul_add]
  -- Plateau part: 2 * ∫_{0}^{a} F(x) dx = (1 - p) * φ(0)
  have hplateau : 2 * ∫ x in Ioc 0 a, F x = (1 - pFun s r) * φ 0 := by
    have hcongr : ∀ x ∈ Ioc 0 a, F x = φ 0 * (bFun s r / (2 * s)) := by
      intro x hx
      simp only [F]
      have hm1 : mFun s r x = 1 := mFun_eq_one_of_le hs hr (by rw [abs_of_pos hx.1]; exact hx.2)
      rw [hm1, Real.log_one, neg_zero, hFun_eq_b_mul_m hs hr, hm1, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le ha_nn, sub_zero]
    have h1mp : 1 - pFun s r = a * bFun s r / s := by
      rw [pFun_eq_b_mul_min_div hs hr, bFun_eq_min_div hr]
      rcases le_total s r with h | h
      · rw [ha_def, abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; field_simp [hs.ne', hr.ne']; ring
      · rw [ha_def, abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; field_simp [hs.ne', hr.ne']
    rw [h1mp]; ring
  -- Sloping part: 2 * ∫_{a}^{c} F(x) dx = p * ∫_0^∞ φ(v) * 2 e^{-2v} dv
  have hslope : 2 * ∫ x in Ioc a c, F x =
      pFun s r * ∫ v in Ioi (0 : ℝ), φ v * (2 * Real.exp (-2 * v)) := by
    -- Substitute x = c - 2 * min s r * exp(-v) on v ∈ (0, ∞)
    let g : ℝ → ℝ := fun v => c - 2 * min s r * Real.exp (-v)
    let g' : ℝ → ℝ := fun v => 2 * min s r * Real.exp (-v)
    have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt g (g' v) (Ioi 0) v := by
      intro v _
      have h1 : HasDerivAt (fun v : ℝ => -v) (-1) v := hasDerivAt_neg v
      have h2 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (Real.exp (-v) * (-1)) v := h1.exp
      have h3 : HasDerivAt (fun v : ℝ => 2 * min s r * Real.exp (-v)) (2 * min s r * (Real.exp (-v) * (-1))) v :=
        h2.const_mul _
      have h4 : HasDerivAt g (0 - 2 * min s r * (Real.exp (-v) * (-1))) v :=
        (hasDerivAt_const v c).sub h3
      convert h4.hasDerivWithinAt using 1
      simp only [g']; ring
    have hinj : InjOn g (Ioi (0 : ℝ)) := by
      intro v1 _ v2 _ heq
      simp only [g] at heq
      have h1 : Real.exp (-v1) = Real.exp (-v2) := by
        have : 2 * min s r * Real.exp (-v1) = 2 * min s r * Real.exp (-v2) := by linarith
        exact mul_left_cancel₀ (by linarith) this
      linarith [Real.exp_injective h1]
    have himg : g '' Ioi (0 : ℝ) = Ioo a c := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        have he_pos : 0 < Real.exp (-v) := Real.exp_pos _
        have he_lt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hv])
        exact ⟨by simp only [g]; nlinarith, by simp only [g]; nlinarith⟩
      · intro hx
        set u := (c - x) / (2 * min s r)
        have hu_pos : 0 < u := div_pos (by linarith [hx.2]) (by linarith)
        have hu_lt : u < 1 := by
          rw [div_lt_one (by linarith)]
          linarith [hx.1]
        refine ⟨-Real.log u, ?_, ?_⟩
        · simp only [mem_Ioi]; linarith [Real.log_neg hu_pos hu_lt]
        · simp only [g, neg_neg, Real.exp_log hu_pos, u]
          field_simp [hmin_pos.ne']
    have hIoo : ∫ x in Ioc a c, F x = ∫ x in Ioo a c, F x := integral_Ioc_eq_integral_Ioo
    rw [hIoo, ← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj F]
    rw [← integral_const_mul, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv_pos : 0 < v := mem_Ioi.mp hv
    have he_pos : 0 < Real.exp (-v) := Real.exp_pos _
    have he_lt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgx : isSloping s r (g v) := by
      have hg_pos : 0 < g v := by simp only [g]; nlinarith
      rw [isSloping, abs_of_pos hg_pos]
      exact ⟨by simp only [g]; nlinarith, by simp only [g]; nlinarith⟩
    have hmg : mFun s r (g v) = Real.exp (-v) := by
      rw [mFun_eq_slope hs hr hgx]
      have hg_pos : 0 < g v := by simp only [g]; nlinarith
      rw [abs_of_pos hg_pos]
      simp only [g]
      field_simp [hmin_pos.ne']; ring
    have hhg : hFun s r (g v) = bFun s r * Real.exp (-v) := by
      rw [hFun_eq_b_mul_m hs hr, hmg]
    have hg'_pos : 0 < g' v := by simp only [g']; positivity
    simp only [smul_eq_mul, abs_of_pos hg'_pos, F, hmg, hhg, Real.log_exp, neg_neg]
    rw [pFun_eq_b_mul_min_div hs hr]
    have hexp : Real.exp (-v) * Real.exp (-v) = Real.exp (-2 * v) := by
      rw [← Real.exp_add]; ring_nf
    simp only [g']
    calc
      2 * (2 * min s r * Real.exp (-v) * (φ v * (bFun s r * Real.exp (-v) / (2 * s))))
          = bFun s r * min s r / s * (φ v * (2 * (Real.exp (-v) * Real.exp (-v)))) := by ring
      _ = bFun s r * min s r / s * (φ v * (2 * Real.exp (-2 * v))) := by rw [hexp]
  rw [hplateau, hslope]

end

end R363
