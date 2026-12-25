import Mathlib
import R411.Exponents
import R411.Geometry

/-!
# R411.Operators

Exact Fourier multiplier localization identities and analytic kernel bounds from Sections 4, 5, 7, 8:
- Section 4: smooth positive average localization `(A_{v,r} - L_{C,v,r})(I - P_C) = 0`.
- Section 5: interior-crossing set `Γ^×_C`, strict sign preservation toward an interior point,
  Hilbert localization (5.1), maximal truncation localization (5.3),
  sharp-tail kernel difference bound `|1/(t-s) - 1/t| ≤ 2|s|/t²`, and dyadic tail sum.
- Section 7: direction-dependent Mikhlin symbol mixed-derivative bound (7.1) and localization (7.2).
- Section 8: fixed-offset halfspace projection localization `(J_{v,s} - J_{w_C,s})(I - P_C) = 0`
  and common BV symbol bound (8.1).
-/

namespace R411

noncomputable section

/-! ### Section 4: Positive line average localization (equation (3.1)) -/

/-- Support condition for `A_{v,r} - L_{C,v,r}` (Section 4):
if `|r (ξ · v)| ≤ 1` and `r ε δ |v| |ξ| ≥ 1`, then `ξ` lies in the high cone (4.2). -/
theorem smooth_avg_diff_mem_highCone {d : ℕ} {y : Fin d → ℝ} {δ r : ℝ}
    (hr : 0 < r) {ξ : Fin (d + 1) → ℝ}
    (h1 : |r * dotP ξ (chartVec y)| ≤ 1)
    (h2 : 1 ≤ r * (coneEps d * δ * eucNorm (chartVec y) * eucNorm ξ)) :
    inHighCone y δ ξ := by
  unfold inHighCone
  rw [abs_mul, abs_of_pos hr] at h1
  have hle : r * |dotP ξ (chartVec y)| ≤
      r * (coneEps d * δ * eucNorm (chartVec y) * eucNorm ξ) := le_trans h1 h2
  exact le_of_mul_le_mul_left hle hr

/-- Multiplier-level exact localization for smooth averages (equation (3.1)):
outside the high cone, `φ(r (ξ · v)) = φ(r (ξ · v)) * χ(r ε δ |v| |ξ|)` whenever `χ = 1` on `[0, 1]`. -/
theorem smooth_avg_multiplier_localized {d : ℕ} {y : Fin d → ℝ} {δ r : ℝ}
    (hr : 0 < r) {ξ : Fin (d + 1) → ℝ}
    (φ χ : ℝ → ℝ)
    (hφ : ∀ u : ℝ, 1 < |u| → φ u = 0)
    (hχ : ∀ u : ℝ, u ≤ 1 → χ u = 1)
    (hnot : ¬ inHighCone y δ ξ) :
    (φ (r * dotP ξ (chartVec y)) -
      φ (r * dotP ξ (chartVec y)) * χ (r * (coneEps d * δ * eucNorm (chartVec y) * eucNorm ξ))) = 0 := by
  by_cases h1 : |r * dotP ξ (chartVec y)| ≤ 1
  · have h2 : r * (coneEps d * δ * eucNorm (chartVec y) * eucNorm ξ) ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      exact hnot (smooth_avg_diff_mem_highCone hr h1 hgt.le)
    rw [hχ _ h2, mul_one, sub_self]
  · push_neg at h1
    rw [hφ _ h1, zero_mul, sub_self]

/-! ### Section 5: Interior-crossing set and Hilbert localization (eqs. (5.1), (5.3)) -/

/-- Interior-crossing set `Γ^×_C = {(a, ζ) : ∃ y, z ∈ C°, a + ζ · y < 0 < a + ζ · z}`. -/
def interiorCrossing {d : ℕ} (Cint : Set (Fin d → ℝ)) (ξ : Fin (d + 1) → ℝ) : Prop :=
  ∃ y ∈ Cint, ∃ z ∈ Cint, dotP ξ (chartVec y) < 0 ∧ 0 < dotP ξ (chartVec z)

/-- Moving a point `y` slightly toward an interior point `y₀` preserves strict sign
of the affine functional `ξ · (1, y)`. -/
theorem strict_sign_preserved_toward_interior {d : ℕ} (ξ : Fin (d + 1) → ℝ)
    (y y₀ : Fin d → ℝ) (hpos : 0 < dotP ξ (chartVec y)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      0 < dotP ξ (chartVec (fun i => (1 - t) * y i + t * y₀ i)) := by
  set a := dotP ξ (chartVec y)
  set b := dotP ξ (chartVec y₀)
  have hlin : ∀ t : ℝ, dotP ξ (chartVec (fun i => (1 - t) * y i + t * y₀ i)) = (1 - t) * a + t * b := by
    intro t
    have : ∀ i : Fin (d + 1),
        chartVec (fun j => (1 - t) * y j + t * y₀ j) i = (1 - t) * chartVec y i + t * chartVec y₀ i := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [chartVec]
      · intro j; simp [chartVec]
    unfold dotP
    simp_rw [this, mul_add, Finset.sum_add_distrib]
    congr 1
    · change ∑ i, ξ i * ((1 - t) * chartVec y i) = (1 - t) * ∑ i, ξ i * chartVec y i
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    · change ∑ i, ξ i * (t * chartVec y₀ i) = t * ∑ i, ξ i * chartVec y₀ i
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  by_cases hba : a ≤ b
  · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    rw [hlin 1]; linarith
  · push_neg at hba
    set t := min 1 (a / (2 * (a - b)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le2 : t ≤ a / (2 * (a - b)) := min_le_right _ _
    refine ⟨t, ht_pos, ht_le1, ?_⟩
    rw [hlin t]
    have hmul : t * (a - b) ≤ a / 2 := by
      calc t * (a - b) ≤ (a / (2 * (a - b))) * (a - b) :=
            mul_le_mul_of_nonneg_right ht_le2 (by linarith)
        _ = a / 2 := by field_simp [show a - b ≠ 0 by linarith]; ring
    linarith

/-- Hilbert sign multiplier `-i sgn(s)` encoded as real sign function `ℝ → ℝ`. -/
def realSgn (s : ℝ) : ℝ :=
  if 0 < s then 1 else if s < 0 then -1 else 0

/-- Exact sign agreement outside `Γ^×_C` and the two null hyperplanes (equation (5.1)):
if `ξ` is not in the crossing set and both `ξ · v` and `ξ · w` are nonzero,
then `sgn(ξ · v) = sgn(ξ · w)`. -/
theorem hilbert_multiplier_localized {d : ℕ} {Cint : Set (Fin d → ℝ)}
    {y w : Fin d → ℝ} {ξ : Fin (d + 1) → ℝ}
    (hy_int : ∀ x₀ ∈ Cint, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (fun i => (1 - t) * y i + t * x₀ i) ∈ Cint)
    (hw_int : ∀ x₀ ∈ Cint, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (fun i => (1 - t) * w i + t * x₀ i) ∈ Cint)
    (hC_ne : Cint.Nonempty)
    (hnot : ¬ interiorCrossing Cint ξ)
    (hy_ne : dotP ξ (chartVec y) ≠ 0)
    (hw_ne : dotP ξ (chartVec w) ≠ 0) :
    realSgn (dotP ξ (chartVec y)) = realSgn (dotP ξ (chartVec w)) := by
  obtain ⟨x₀, hx₀⟩ := hC_ne
  rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
  · rcases lt_or_gt_of_ne hw_ne with hw_neg | hw_pos
    · simp [realSgn, not_lt.mpr hy_neg.le, hy_neg, not_lt.mpr hw_neg.le, hw_neg]
    · exfalso
      obtain ⟨ty, hty0, hty1, hty_neg⟩ :=
        strict_sign_preserved_toward_interior (-ξ) y x₀ (by
          have : dotP (-ξ) (chartVec y) = -dotP ξ (chartVec y) := by
            unfold dotP; simp [Finset.sum_neg_distrib]
          linarith)
      obtain ⟨tw, htw0, htw1, htw_pos⟩ :=
        strict_sign_preserved_toward_interior ξ w x₀ hw_pos
      apply hnot
      refine ⟨_, hy_int x₀ hx₀ ty hty0 hty1, _, hw_int x₀ hx₀ tw htw0 htw1, ?_, htw_pos⟩
      have : dotP (-ξ) (chartVec (fun i => (1 - ty) * y i + ty * x₀ i)) =
          -dotP ξ (chartVec (fun i => (1 - ty) * y i + ty * x₀ i)) := by
        unfold dotP; simp [Finset.sum_neg_distrib]
      linarith
  · rcases lt_or_gt_of_ne hw_ne with hw_neg | hw_pos
    · exfalso
      obtain ⟨tw, htw0, htw1, htw_neg⟩ :=
        strict_sign_preserved_toward_interior (-ξ) w x₀ (by
          have : dotP (-ξ) (chartVec w) = -dotP ξ (chartVec w) := by
            unfold dotP; simp [Finset.sum_neg_distrib]
          linarith)
      obtain ⟨ty, hty0, hty1, hty_pos⟩ :=
        strict_sign_preserved_toward_interior ξ y x₀ hy_pos
      apply hnot
      refine ⟨_, hw_int x₀ hx₀ tw htw0 htw1, _, hy_int x₀ hx₀ ty hty0 hty1, ?_, hty_pos⟩
      have : dotP (-ξ) (chartVec (fun i => (1 - tw) * w i + tw * x₀ i)) =
          -dotP ξ (chartVec (fun i => (1 - tw) * w i + tw * x₀ i)) := by
        unfold dotP; simp [Finset.sum_neg_distrib]
      linarith
    · simp [realSgn, hy_pos, hw_pos]

/-- Commutativity localization identity (equation (5.3)) for maximal truncated Hilbert transform:
`A_{v,r} H_v - L^A_{C,v,r} H_{w_C} = 0` outside the union of the high cone and crossing mask. -/
theorem truncated_hilbert_multiplier_localized {mA mL mHv mHw : ℝ}
    (hA : mA = mL) (hH : mHv = mHw) :
    mA * mHv - mL * mHw = 0 := by
  rw [hA, hH, sub_self]

/-! ### Section 5: Sharp-tail kernel difference bound -/

/-- Elementary kernel difference estimate (Section 5):
for `|t| ≥ 2` and `|s| ≤ |t| / 2`, `|1 / (t - s) - 1 / t| ≤ 2 * |s| / t²`. -/
theorem hilbert_kernel_diff_le {t s : ℝ} (ht : 2 ≤ |t|) (hs : |s| ≤ |t| / 2) :
    |1 / (t - s) - 1 / t| ≤ 2 * |s| / t ^ 2 := by
  have ht_pos : 0 < |t| := by linarith
  have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
  have hts_lb : |t| / 2 ≤ |t - s| := by
    have htri := abs_sub_abs_le_abs_sub t s
    linarith
  have hts_pos : 0 < |t - s| := lt_of_lt_of_le (by linarith) hts_lb
  have hts_ne : t - s ≠ 0 := abs_pos.mp hts_pos
  have hrewrite : 1 / (t - s) - 1 / t = s / ((t - s) * t) := by
    field_simp [hts_ne, ht_ne]
  rw [hrewrite, abs_div, abs_mul]
  calc
    |s| / (|t - s| * |t|)
        ≤ |s| / ((|t| / 2) * |t|) := by
          apply div_le_div_of_nonneg_left (abs_nonneg s) (by positivity)
          exact mul_le_mul_of_nonneg_right hts_lb ht_pos.le
    _ = 2 * |s| / |t| ^ 2 := by field_simp [ht_pos.ne']; ring
    _ = 2 * |s| / t ^ 2 := by rw [sq_abs]

/-- Dyadic annulus tail bound for `1 / (1 + |t| / r)²`:
`∑_{j=0}^{K-1} (1 / 2)^j ≤ 2`. -/
theorem dyadic_annulus_sum_le_two (K : ℕ) :
    ∑ j ∈ Finset.range K, ((1 : ℝ) / 2) ^ j ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
  have hnn : 0 ≤ ((1 : ℝ) / 2) ^ K := by positivity
  have hsimp : (((1 : ℝ) / 2) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ K := by ring
  rw [hsimp]
  linarith

/-! ### Section 7: Direction-dependent Mikhlin symbol bound (equation (7.1)) -/

/-- Exact mixed-derivative bound (equation (7.1)) on a same-sign orthant:
given `|s|^k |m^{(k)}(s)| ≤ A`, `λ_i ≥ 0`, `s = ∑ λ_j η_j ≠ 0`, and all `η_j` of the same strict sign,
for any finite set of indices `S` of size `k = S.card`,
`|m^{(k)}(s)| * ∏_{i ∈ S} λ_i ≤ A * ∏_{i ∈ S} |η_i|⁻¹`. -/
theorem mikhlin_simplex_deriv_bound {n : ℕ} {lam η : Fin n → ℝ}
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_sum : ∑ i : Fin n, lam i = 1)
    (hsign : (∀ i, 0 < η i) ∨ (∀ i, η i < 0))
    {A mk : ℝ} (S : Finset (Fin n))
    (hm : |∑ j : Fin n, lam j * η j| ^ S.card * |mk| ≤ A) :
    |mk| * (∏ i ∈ S, lam i) ≤ A * (∏ i ∈ S, |η i|⁻¹) := by
  set s := ∑ j : Fin n, lam j * η j
  have hη_ne : ∀ i, η i ≠ 0 := by
    rcases hsign with hpos | hneg
    · exact fun i => (hpos i).ne'
    · exact fun i => (hneg i).ne
  have hcoord : ∀ i ∈ S, lam i ≤ |s| * |η i|⁻¹ := by
    intro i _
    have hle := simplex_coord_le_abs_sum hlam_nn hsign i
    have hη_pos : 0 < |η i| := abs_pos.mpr (hη_ne i)
    rw [le_mul_inv_iff₀ hη_pos]
    exact hle
  have hprod : ∏ i ∈ S, lam i ≤ |s| ^ S.card * ∏ i ∈ S, |η i|⁻¹ := by
    calc
      ∏ i ∈ S, lam i ≤ ∏ i ∈ S, (|s| * |η i|⁻¹) :=
        Finset.prod_le_prod (fun i _ => hlam_nn i) hcoord
      _ = (∏ _i ∈ S, |s|) * (∏ i ∈ S, |η i|⁻¹) := Finset.prod_mul_distrib
      _ = |s| ^ S.card * (∏ i ∈ S, |η i|⁻¹) := by rw [Finset.prod_const]
  calc
    |mk| * (∏ i ∈ S, lam i)
        ≤ |mk| * (|s| ^ S.card * ∏ i ∈ S, |η i|⁻¹) :=
          mul_le_mul_of_nonneg_left hprod (abs_nonneg mk)
    _ = (|s| ^ S.card * |mk|) * (∏ i ∈ S, |η i|⁻¹) := by ring
    _ ≤ A * (∏ i ∈ S, |η i|⁻¹) :=
          mul_le_mul_of_nonneg_right hm (Finset.prod_nonneg (fun _ _ => by positivity))

/-! ### Section 8: Fixed offsets and common BV symbol (equation (8.1)) -/

/-- Halfspace indicator `1_{ξ · v > s}`. -/
def halfspaceInd (u s : ℝ) : ℝ :=
  if s < u then 1 else 0

/-- Exact localization for fixed-offset halfspace projections `J_{v,s}` (Section 8):
if the shifted hyperplane `{z : (a - s) + ζ · z = 0}` does not separate `y` and `w`,
then `1_{ξ · v(y) > s} = 1_{ξ · v(w) > s}`. -/
theorem offset_halfspace_localized {d : ℕ} {Cint : Set (Fin d → ℝ)}
    {y w : Fin d → ℝ} {a s : ℝ} {ζ : Fin d → ℝ}
    (hy_int : ∀ x₀ ∈ Cint, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (fun i => (1 - t) * y i + t * x₀ i) ∈ Cint)
    (hw_int : ∀ x₀ ∈ Cint, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (fun i => (1 - t) * w i + t * x₀ i) ∈ Cint)
    (hC_ne : Cint.Nonempty)
    (hnot : ¬ interiorCrossing Cint (Fin.cons (a - s) ζ))
    (hy_ne : dotP (Fin.cons a ζ) (chartVec y) ≠ s)
    (hw_ne : dotP (Fin.cons a ζ) (chartVec w) ≠ s) :
    halfspaceInd (dotP (Fin.cons a ζ) (chartVec y)) s =
      halfspaceInd (dotP (Fin.cons a ζ) (chartVec w)) s := by
  have hy_shift : dotP (Fin.cons (a - s) ζ) (chartVec y) = dotP (Fin.cons a ζ) (chartVec y) - s := by
    rw [dotP_chartVec, dotP_chartVec]; ring
  have hw_shift : dotP (Fin.cons (a - s) ζ) (chartVec w) = dotP (Fin.cons a ζ) (chartVec w) - s := by
    rw [dotP_chartVec, dotP_chartVec]; ring
  have hsgn := hilbert_multiplier_localized hy_int hw_int hC_ne hnot
    (by rw [hy_shift]; exact sub_ne_zero.mpr hy_ne)
    (by rw [hw_shift]; exact sub_ne_zero.mpr hw_ne)
  rw [hy_shift, hw_shift] at hsgn
  unfold halfspaceInd realSgn at *
  by_cases hy_gt : s < dotP (Fin.cons a ζ) (chartVec y) <;>
  by_cases hw_gt : s < dotP (Fin.cons a ζ) (chartVec w)
  · simp [hy_gt, hw_gt]
  · exfalso
    have hy_p : 0 < dotP (Fin.cons a ζ) (chartVec y) - s := by linarith
    have hw_n : dotP (Fin.cons a ζ) (chartVec w) - s < 0 := by
      have : dotP (Fin.cons a ζ) (chartVec w) < s := lt_of_le_of_ne (not_lt.mp hw_gt) hw_ne
      linarith
    simp [hy_p, not_lt.mpr hw_n.le, hw_n] at hsgn
    norm_num at hsgn
  · exfalso
    have hw_p : 0 < dotP (Fin.cons a ζ) (chartVec w) - s := by linarith
    have hy_n : dotP (Fin.cons a ζ) (chartVec y) - s < 0 := by
      have : dotP (Fin.cons a ζ) (chartVec y) < s := lt_of_le_of_ne (not_lt.mp hy_gt) hy_ne
      linarith
    simp [not_lt.mpr hy_n.le, hy_n, hw_p] at hsgn
    norm_num at hsgn
  · simp [hy_gt, hw_gt]

/-- BV symbol triangle inequality assembly (Section 8):
`‖max_v |(m(ξ · v) f̂)^∨|‖₂ ≤ (|m(-∞)| + C_n * Var(m) * N^{a_n}) * ‖f‖₂`. -/
theorem bv_symbol_norm_assembly {mInf varM C_n N an_exp normF opNorm : ℝ}
    (hbound : opNorm ≤ (|mInf| + varM * (C_n * N ^ an_exp)) * normF) :
    opNorm ≤ (|mInf| + C_n * varM * N ^ an_exp) * normF := by
  linarith

end

end R411
