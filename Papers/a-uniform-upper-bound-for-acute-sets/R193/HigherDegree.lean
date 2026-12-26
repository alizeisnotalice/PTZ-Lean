import R193.Chebyshev
import R193.ModelLaw
import Mathlib.Tactic

namespace R193

open Real

/-- The Section 2 envelope `F_t(w) = 1` for `w ≤ t`, and `T_k(2w/t - 1)` for `w > t`. -/
noncomputable def envelope (k : ℕ) (t w : ℝ) : ℝ :=
  if w ≤ t then 1 else (chebT k).eval (2 * w / t - 1)

/-- Fradelizi's Corollary 4 tail comparison hypothesis (Section 2):
for every `a ≥ 1`, `Pr(Z > u * T_k(a)) ≤ S((1 + a) * t / 2)`. -/
def HasFradeliziTail (k : ℕ) (u t : ℝ) (tailZ S : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 1 ≤ a → tailZ (u * (chebT k).eval a) ≤ S ((1 + a) * t / 2)

/-- Restating Fradelizi's tail comparison directly in terms of `w ≥ t` via `a = 2w/t - 1`. -/
lemma fradelizi_tail_at_w {k : ℕ} {u t w : ℝ} {tailZ S : ℝ → ℝ}
    (ht : 0 < t) (hw : t ≤ w) (hF : HasFradeliziTail k u t tailZ S) :
    tailZ (u * (chebT k).eval (2 * w / t - 1)) ≤ S w := by
  have ha : 1 ≤ 2 * w / t - 1 := by
    have : 1 ≤ w / t := (one_le_div ht).mpr hw
    have : 2 * w / t = 2 * (w / t) := by ring
    linarith
  have h := hF (2 * w / t - 1) ha
  have hw_eq : (1 + (2 * w / t - 1)) * t / 2 = w := by
    field_simp
  rwa [hw_eq] at h

lemma envelope_ge_one {k : ℕ} {t w : ℝ} (ht : 0 < t) : 1 ≤ envelope k t w := by
  unfold envelope
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    have ha : 1 ≤ 2 * w / t - 1 := by
      have : 1 ≤ w / t := (one_le_div ht).mpr (le_of_lt h)
      have : 2 * w / t = 2 * (w / t) := by ring
      linarith
    exact chebT_ge_one ha

/-- Pointwise bound above the threshold: for `k ≥ 1`, `t > 0`, `w > t`, `r > 0`,
`F_t(w)^r ≤ 2^((2k-1)r) * (w/t)^(kr)`. -/
theorem envelope_rpow_le {k : ℕ} (hk : 1 ≤ k) {t w r : ℝ}
    (ht : 0 < t) (hw : t < w) (hr : 0 < r) :
    (envelope k t w) ^ r ≤
      (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * (w / t) ^ ((k : ℝ) * r) := by
  have hwt : 1 ≤ w / t := (one_le_div ht).mpr (le_of_lt hw)
  have ha : 1 ≤ 2 * w / t - 1 := by
    have : 2 * w / t = 2 * (w / t) := by ring
    linarith
  have hle_2wt : 2 * w / t - 1 ≤ 2 * (w / t) := by
    have : 2 * w / t = 2 * (w / t) := by ring
    linarith
  have hcheb : (chebT k).eval (2 * w / t - 1) ≤
      (2 : ℝ) ^ (2 * k - 1) * (w / t) ^ k := by
    calc
      (chebT k).eval (2 * w / t - 1)
          ≤ (2 : ℝ) ^ (k - 1) * (2 * w / t - 1) ^ k := chebT_le_pow hk ha
      _ ≤ (2 : ℝ) ^ (k - 1) * (2 * (w / t)) ^ k := by
            gcongr
      _ = ((2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ k) * (w / t) ^ k := by
            rw [mul_pow]; ring
      _ = (2 : ℝ) ^ (2 * k - 1) * (w / t) ^ k := by
            rw [← pow_add]
            congr 1
            exact congrArg ((2 : ℝ) ^ ·) (by omega)
  have hnn_env : 0 ≤ envelope k t w := le_trans zero_le_one (envelope_ge_one ht)
  have henv_eq : envelope k t w = (chebT k).eval (2 * w / t - 1) := by
    unfold envelope
    exact if_neg (not_le_of_gt hw)
  rw [henv_eq] at hnn_env ⊢
  calc
    ((chebT k).eval (2 * w / t - 1)) ^ r
        ≤ ((2 : ℝ) ^ (2 * k - 1) * (w / t) ^ k) ^ r :=
          Real.rpow_le_rpow hnn_env hcheb (le_of_lt hr)
    _ = ((2 : ℝ) ^ (2 * k - 1)) ^ r * ((w / t) ^ k) ^ r :=
          Real.mul_rpow (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * (w / t) ^ ((k : ℝ) * r) := by
          congr 1
          · rw [← Real.rpow_natCast (2 : ℝ) (2 * k - 1),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
            push_cast
            rfl
          · rw [← Real.rpow_natCast (w / t) k,
                ← Real.rpow_mul (by linarith : 0 ≤ w / t)]

/-- Constant `2^(2 - 1/k) * m_h^(1/h)` appearing in Theorem 1.1 for `k ≥ 2`. -/
noncomputable def C_high (k : ℕ) (r m_h : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 - 1 / (k : ℝ)) * m_h ^ (1 / ((k : ℝ) * r))

lemma C_high_rpow_h {k : ℕ} (hk : 1 ≤ k) {r m_h : ℝ} (hr : 0 < r) (hm : 0 < m_h) :
    (C_high k r m_h) ^ ((k : ℝ) * r) =
      (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * m_h := by
  unfold C_high
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hh_pos : 0 < (k : ℝ) * r := mul_pos hk_pos hr
  rw [Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  · rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    field_simp
    ring
  · rw [← Real.rpow_mul (le_of_lt hm)]
    have : 1 / ((k : ℝ) * r) * ((k : ℝ) * r) = 1 := by field_simp
    rw [this, Real.rpow_one]

/-- Algebraic heart of Section 3 (eq. 3.4):
`p^h * E[(Z/u)^r] ≤ A * m_h`. -/
theorem higherDegree_moment_bound {k : ℕ} (hk : 2 ≤ k) {r p t E_below E_above m_h E_Z : ℝ}
    (hr : 0 < r) (hp0 : 0 ≤ p) (hpt : p ≤ t) (ht : 0 < t)
    (hE_below : p ^ ((k : ℝ) * r + 1) / ((k : ℝ) * r + 1) ≤ E_below)
    (hE_above_nn : 0 ≤ E_above)
    (hm_eq : m_h = E_below + E_above)
    (hE_Z : E_Z ≤ p + (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * (t ^ ((k : ℝ) * r))⁻¹ * E_above) :
    p ^ ((k : ℝ) * r) * E_Z ≤ (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * m_h := by
  set h : ℝ := (k : ℝ) * r
  set A : ℝ := (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hh_pos : 0 < h := mul_pos hk_pos hr
  have hA_ge : 1 + h ≤ A := exp_coeff_bound hk hr
  have hA_pos : 0 < A := by linarith
  have hph_nn : 0 ≤ p ^ h := Real.rpow_nonneg hp0 h
  have hpt_pow : p ^ h * (t ^ h)⁻¹ ≤ 1 := by
    have hth_pos : 0 < t ^ h := Real.rpow_pos_of_pos ht h
    rw [mul_inv_le_iff₀ hth_pos, one_mul]
    exact Real.rpow_le_rpow hp0 hpt (le_of_lt hh_pos)
  have hph_mul_p : p ^ h * p = p ^ (h + 1) := by
    conv_rhs => rw [Real.rpow_add_of_nonneg hp0 (le_of_lt hh_pos) zero_le_one, Real.rpow_one]
  calc
    p ^ h * E_Z
        ≤ p ^ h * (p + A * (t ^ h)⁻¹ * E_above) := by gcongr
    _ = p ^ (h + 1) + A * (p ^ h * (t ^ h)⁻¹) * E_above := by
          rw [mul_add, hph_mul_p]; ring
    _ ≤ p ^ (h + 1) + A * E_above := by
          have : A * (p ^ h * (t ^ h)⁻¹) * E_above ≤ A * 1 * E_above := by
            gcongr
          linarith
    _ = A * (E_below + E_above) + (p ^ (h + 1) - A * E_below) := by ring
    _ ≤ A * (E_below + E_above) + (p ^ (h + 1) - A * (p ^ (h + 1) / (h + 1))) := by
          have : A * (p ^ (h + 1) / (h + 1)) ≤ A * E_below := by gcongr
          linarith
    _ = A * m_h + p ^ (h + 1) * (1 - A / (h + 1)) := by
          rw [hm_eq]; ring
    _ ≤ A * m_h := by
          have hfrac : 1 ≤ A / (h + 1) := (one_le_div (by linarith)).mpr (by linarith)
          have hterm : p ^ (h + 1) * (1 - A / (h + 1)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hp0 (h + 1)) (by linarith)
          linarith

/-- Sharp Carbery–Wright upper bound for `k ≥ 2` and `0 < p < 1` (Section 3). -/
theorem higherDegree_upper_bound {k : ℕ} (hk : 2 ≤ k) {r u N_r p t E_below E_above m_h : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hNr : 0 < N_r)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpt : p ≤ t) (ht : 0 < t)
    (hE_below : p ^ ((k : ℝ) * r + 1) / ((k : ℝ) * r + 1) ≤ E_below)
    (hE_above_nn : 0 ≤ E_above)
    (hm_eq : m_h = E_below + E_above)
    (hm_pos : 0 < m_h)
    (hNr_bound : (N_r / u) ^ r ≤
      p + (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * (t ^ ((k : ℝ) * r))⁻¹ * E_above) :
    p ≤ C_high k r m_h * (u / N_r) ^ (1 / (k : ℝ)) := by
  set h : ℝ := (k : ℝ) * r
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hh_pos : 0 < h := mul_pos hk_pos hr
  have hmom := higherDegree_moment_bound hk hr hp0 hpt ht hE_below hE_above_nn hm_eq hNr_bound
  have hpow_le : p ^ h ≤ (C_high k r m_h * (u / N_r) ^ (1 / (k : ℝ))) ^ h := by
    have hCh : (C_high k r m_h) ^ h = (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * m_h :=
      C_high_rpow_h (by omega) hr hm_pos
    have huN : ((u / N_r) ^ (1 / (k : ℝ))) ^ h = (u / N_r) ^ r := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      change 1 / (k : ℝ) * ((k : ℝ) * r) = r
      field_simp
    have hmul_pos : 0 < (N_r / u) ^ r := Real.rpow_pos_of_pos (by positivity) r
    have hinv : (u / N_r) ^ r = ((N_r / u) ^ r)⁻¹ := by
      rw [← Real.inv_rpow (by positivity)]
      congr 1
      field_simp
    rw [Real.mul_rpow (by unfold C_high; positivity) (by positivity), hCh, huN, hinv]
    exact (le_mul_inv_iff₀ hmul_pos).mpr hmom
  have h1 : (p ^ h) ^ (1 / h) ≤ ((C_high k r m_h * (u / N_r) ^ (1 / (k : ℝ))) ^ h) ^ (1 / h) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hp0 h) hpow_le (by positivity)
  have hinv_h : h * (1 / h) = 1 := by field_simp
  rwa [← Real.rpow_mul hp0,
       ← Real.rpow_mul (by unfold C_high; positivity),
       hinv_h, Real.rpow_one, Real.rpow_one] at h1

/-- Boundary case `p = 1` for `k ≥ 2`: uses `N_r ≤ u` and `A * m_h ≥ A / (1 + h) ≥ 1`. -/
theorem higherDegree_boundary_p_one {k : ℕ} (hk : 2 ≤ k) {r u N_r m_h : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hNr : 0 < N_r) (hNr_le : N_r ≤ u)
    (hm_ge : 1 / ((k : ℝ) * r + 1) ≤ m_h) :
    1 ≤ C_high k r m_h * (u / N_r) ^ (1 / (k : ℝ)) := by
  set h : ℝ := (k : ℝ) * r
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hh_pos : 0 < h := mul_pos hk_pos hr
  have hA_ge : 1 + h ≤ (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) := exp_coeff_bound hk hr
  have hm_pos : 0 < m_h := lt_of_lt_of_le (by positivity) hm_ge
  have hAm_ge_one : 1 ≤ (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * m_h := by
    calc
      1 = (h + 1) * (1 / (h + 1)) := by field_simp
      _ ≤ (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * m_h := by
            gcongr
            linarith
  have hCh_ge_one : 1 ≤ C_high k r m_h := by
    have hpow := C_high_rpow_h (by omega : 1 ≤ k) hr hm_pos
    have h1 : (1 : ℝ) ^ (1 / h) ≤ ((C_high k r m_h) ^ h) ^ (1 / h) := by
      refine Real.rpow_le_rpow zero_le_one ?_ (by positivity)
      rw [hpow]; exact hAm_ge_one
    rw [Real.one_rpow, ← Real.rpow_mul (by unfold C_high; positivity),
        show h * (1 / h) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have huN_ge_one : 1 ≤ (u / N_r) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow ((one_le_div hNr).mpr hNr_le) (by positivity)
  exact one_le_mul_of_one_le_of_one_le hCh_ge_one huN_ge_one

end R193
