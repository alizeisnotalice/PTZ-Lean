import R363.Occupation

/-!
# R363 — Section 4: From fixed points to a level set

Proves the pointwise coordinate derivative bounds comparing `(-log h_i)'(l)` to
`VCoord C i l (x i)` (equation `\eqref{der}` of R363):
- On a plateau with `r_i < s_i`: derivative is `0 = a_i B_i / 2`.
- On a plateau with `r_i > s_i`: derivative is `a_i = a_i (1 - B_i / 2)`.
- On the sloping part `|s_i - r_i| < |x_i| < s_i + r_i`:
  derivative is `a_i * (1 - r_i / (s_i + r_i - |x_i|)) ≤ a_i / 2 = VCoord`.

Also defines the Lipschitz clamp `clampFun L h u = min h (max 0 (u - L))`,
proves its exact endpoint and 1-Lipschitz properties, and defines `PointwiseBandHyp`
packaging the FTC consequence on `[l₀, l₁]`.
-/

namespace R363

open MeasureTheory Set Real

noncomputable section

/-- Core algebraic inequality on the sloping part (Section 4, equation before `\eqref{der}`):
for `s, r > 0`, `|s - r| < |x| < s + r`, and `a ≥ 0`,
`a * (1 - r / (s + r - |x|)) ≤ a / 2`. -/
lemma sloping_deriv_le_half {s r x a : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hx : isSloping s r x) (ha : 0 ≤ a) :
    a * (1 - r / (s + r - |x|)) ≤ a / 2 := by
  have hden_pos : 0 < s + r - |x| := by linarith [hx.2]
  have hden_le : s + r - |x| ≤ 2 * r := by
    rcases le_total s r with h | h
    · have : r - s < |x| := by
        have := hx.1; rw [abs_of_nonpos (sub_nonpos.mpr h)] at this; linarith
      linarith
    · have : s - r < |x| := by
        have := hx.1; rw [abs_of_nonneg (sub_nonneg.mpr h)] at this; linarith
      linarith
  have hfrac : (1 / 2 : ℝ) ≤ r / (s + r - |x|) := by
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    linarith
  have h1 : 1 - r / (s + r - |x|) ≤ 1 / 2 := by linarith
  calc a * (1 - r / (s + r - |x|)) ≤ a * (1 / 2) := mul_le_mul_of_nonneg_left h1 ha
    _ = a / 2 := by ring

/-- On the sloping part, `VCoord` equals `a_i / 2` regardless of whether `r_i < s_i` or `r_i ≥ s_i`. -/
lemma VCoord_eq_half_of_sloping {d : ℕ} (C : BoxChain d) (i : Fin d) (l xi : ℝ)
    (hslope : isSloping (C.s i) (C.r i l) xi) :
    VCoord C i l xi = C.a i l / 2 := by
  unfold VCoord
  rw [BFun_eq_one_of_slope hslope]
  split_ifs <;> ring

/-- On the plateau with `r_i < s_i`, `VCoord` equals `0`. -/
lemma VCoord_eq_zero_of_plateau_lt {d : ℕ} (C : BoxChain d) (i : Fin d) (l xi : ℝ)
    (hlt : C.r i l < C.s i) (hplat : |xi| ≤ |C.s i - C.r i l|) :
    VCoord C i l xi = 0 := by
  unfold VCoord
  rw [if_pos hlt, BFun_eq_zero_of_plateau hplat]
  ring

/-- On the plateau with `r_i ≥ s_i`, `VCoord` equals `a_i`. -/
lemma VCoord_eq_a_of_plateau_ge {d : ℕ} (C : BoxChain d) (i : Fin d) (l xi : ℝ)
    (hge : C.s i ≤ C.r i l) (hplat : |xi| ≤ |C.s i - C.r i l|) :
    VCoord C i l xi = C.a i l := by
  unfold VCoord
  rw [if_neg (not_lt.mpr hge), BFun_eq_zero_of_plateau hplat]
  ring

/-- Explicit coordinate derivative of `-log h_i(l, x_i)` on the sloping part:
if `r_i` has derivative `r_i' = a_i * r_i` at `l`, then
`(-log h_i(·, x_i))'(l) = a_i * (1 - r_i / (s_i + r_i - |x_i|))`. -/
lemma hasDerivAt_neg_log_hFun_sloping {s xi : ℝ} {rf : ℝ → ℝ} {l a : ℝ}
    (hs : 0 < s) (hr : 0 < rf l) (hslope : isSloping s (rf l) xi)
    (hr_deriv : HasDerivAt rf (a * rf l) l) :
    HasDerivAt (fun u => -Real.log (hFun s (rf u) xi))
      (a * (1 - rf l / (s + rf l - |xi|))) l := by
  have hden_pos : 0 < s + rf l - |xi| := by linarith [hslope.2]
  -- Locally around `l`, `rf u` is continuous so `isSloping s (rf u) xi` holds on a neighborhood
  have hcont : ContinuousAt rf l := hr_deriv.continuousAt
  have hslope_ev : ∀ᶠ u in nhds l, isSloping s (rf u) xi := by
    have h1 : ∀ᶠ u in nhds l, |s - rf u| < |xi| :=
      ((continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.comp hcont).eventually
        (gt_mem_nhds hslope.1)
    have h2 : ∀ᶠ u in nhds l, |xi| < s + rf u :=
      ((continuous_const.add continuous_id).continuousAt.comp hcont).eventually
        (lt_mem_nhds hslope.2)
    exact h1.and h2
  have hpos_ev : ∀ᶠ u in nhds l, 0 < rf u := hcont.eventually (lt_mem_nhds hr)
  -- On that neighborhood, `-log (hFun s (rf u) xi) = log (2 * rf u) - log (s + rf u - |xi|)`
  have heq_ev : (fun u => -Real.log (hFun s (rf u) xi)) =ᶠ[nhds l]
      (fun u => Real.log (2 * rf u) - Real.log (s + rf u - |xi|)) := by
    filter_upwards [hslope_ev, hpos_ev] with u hu hpu
    have hdu : 0 < s + rf u - |xi| := by linarith [hu.2]
    have hmin_pos : 0 < min s (rf u) := lt_min hs hpu
    have hlen : overlapLen s (rf u) xi = s + rf u - |xi| := by
      have hsum : |s - rf u| + 2 * min s (rf u) = s + rf u := by
        rcases le_total s (rf u) with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
      rw [overlapLen_eq_min, min_eq_right (by linarith [hu.1]), max_eq_right hdu.le]
    unfold hFun
    rw [hlen, Real.log_div hdu.ne' (by linarith : 2 * rf u ≠ 0)]
    ring
  have hd1 : HasDerivAt (fun u => Real.log (2 * rf u)) a l := by
    have h1 := hr_deriv.const_mul 2
    have h2 := h1.log (by linarith : 2 * rf l ≠ 0)
    convert h2 using 1
    field_simp [hr.ne']; ring
  have hd2 : HasDerivAt (fun u => Real.log (s + rf u - |xi|))
      (a * rf l / (s + rf l - |xi|)) l := by
    have h1 := (hr_deriv.const_add s).sub_const |xi|
    exact h1.log hden_pos.ne'
  refine (hd1.sub hd2).congr_of_eventuallyEq heq_ev |>.congr_deriv ?_
  ring

/-- Inequality `\eqref{der}` at a point `l` where every coordinate is either on a plateau
(with `r_i ≠ s_i`) or on the sloping part: the derivative of `T_l(x)` is at most `V_l(x)`. -/
lemma coord_deriv_le_VCoord {d : ℕ} (C : BoxChain d) (i : Fin d) (l xi : ℝ) (dv : ℝ)
    (hpos : |xi| < C.s i + C.r i l)
    (hcase : (|xi| ≤ |C.s i - C.r i l| ∧ C.r i l < C.s i ∧ dv = 0) ∨
             (|xi| ≤ |C.s i - C.r i l| ∧ C.s i ≤ C.r i l ∧ dv = C.a i l) ∨
             (isSloping (C.s i) (C.r i l) xi ∧
               dv = C.a i l * (1 - C.r i l / (C.s i + C.r i l - |xi|)))) :
    dv ≤ VCoord C i l xi := by
  have _ := hpos
  rcases hcase with ⟨hplat, hlt, rfl⟩ | ⟨hplat, hge, rfl⟩ | ⟨hslope, rfl⟩
  · rw [VCoord_eq_zero_of_plateau_lt C i l xi hlt hplat]
  · rw [VCoord_eq_a_of_plateau_ge C i l xi hge hplat]
  · rw [VCoord_eq_half_of_sloping C i l xi hslope]
    exact sloping_deriv_le_half (C.hs_pos i) (C.hr_pos i l) hslope (C.ha_nonneg i l)

/-- Equation `\eqref{der}` summed across all coordinates:
`∑ i, d_i ≤ V_l(x)`. -/
theorem deriv_T_le_V {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) (dvec : Fin d → ℝ)
    (hsum : ∀ i, dvec i ≤ VCoord C i l (x i)) :
    ∑ i : Fin d, dvec i ≤ VFun C l x := by
  rw [VFun_eq_sum_VCoord]
  exact Finset.sum_le_sum fun i _ => hsum i

/-- The Lipschitz clamp function `ψ_{L,h}(u) = min h (max 0 (u - L))` from the proof of Theorem 1.1. -/
def clampFun (L h u : ℝ) : ℝ :=
  min h (max 0 (u - L))

lemma clampFun_eq_zero {L h u : ℝ} (hh : 0 ≤ h) (hu : u ≤ L) :
    clampFun L h u = 0 := by
  unfold clampFun
  rw [max_eq_left (sub_nonpos.mpr hu), min_eq_right hh]

lemma clampFun_eq_h {L h u : ℝ} (hu : L + h ≤ u) :
    clampFun L h u = h := by
  unfold clampFun
  have h1 : h ≤ u - L := by linarith
  have h2 : h ≤ max 0 (u - L) := h1.trans (le_max_right _ _)
  exact min_eq_left h2

lemma clampFun_nonneg {L h u : ℝ} (hh : 0 ≤ h) : 0 ≤ clampFun L h u :=
  le_min hh (le_max_left _ _)

lemma clampFun_le_h (L h u : ℝ) : clampFun L h u ≤ h :=
  min_le_left _ _

lemma clampFun_sub_le {L h u v : ℝ} :
    |clampFun L h u - clampFun L h v| ≤ |u - v| := by
  unfold clampFun
  calc |min h (max 0 (u - L)) - min h (max 0 (v - L))|
      ≤ |max 0 (u - L) - max 0 (v - L)| := abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
    _ ≤ |(u - L) - (v - L)| := abs_max_sub_max_le_max _ _ _ _ |>.trans (by simp)
    _ = |u - v| := by ring_nf

/-- Hypotheses packaging the pointwise FTC consequence from the proof of Theorem 1.1:
for every `x` with `M(x) > λ = exp(-L)` and every `h > 0`,
`h ≤ ∫⁻ l, 1_{L < T_l(x) < L + h ∧ A_l(x) > 0} * V_l(x)`.
(Follows from applying FTC to the locally AC composition `l ↦ clampFun L h (T_l(x))`
between `l₀` with `T_{l₀}(x) < L` and `l₁ > l₀` with `T_{l₁}(x) > L + h`, using `\eqref{der}`.) -/
structure PointwiseBandHyp {d : ℕ} (C : BoxChain d) where
  band_ftc : ∀ L h : ℝ, 0 < h → ∀ x : Fin d → ℝ,
    Real.exp (-L) < maximalAvg C x →
    ENNReal.ofReal h ≤
      ∫⁻ l : ℝ,
        ENNReal.ofReal (if L < negLogAvg C l x ∧ negLogAvg C l x < L + h ∧ 0 < avgFun C l x
          then VFun C l x else 0)

end

end R363
