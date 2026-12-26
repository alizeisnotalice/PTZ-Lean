import R427.Residues
import R427.ActualContours

/-!
# R427 Section 5 & Theorem 1.1: Two-Way Translation and Global Gluing

We formalize:
- Cayley conformal maps `w(ζ) = (ζ - i) / (ζ + i)` and `ζ(w) = i * (1 + w) / (1 - w)`
  between the upper half-plane `ℍ = {ζ : Im ζ > 0}` and the unit disk `𝔻 = {w : ‖w‖ < 1}`.
- Damping factor `h_k(ζ) = B_k / (B_k - i * ζ)` with `|h_k(ζ)| ≤ 1` on `ℍ`.
- Tail product lower bound `∏ (1 - d_k) ≥ 1 - ∑ d_k > 0.99` for `d_k = 2^{-(k+10)}`.
- Foreign product error bound `exp(∑ 2^{-ℓ-2} η_k) - 1 ≤ η_k`.
- Global pointwise inequality (5.4): `|T(ζ)| ≤ Φ(‖F(ζ)‖)` both outside all disks
  `D_k` and inside each `D_k`.
- Conditional analytic witness assembly for Theorem 1.1 (actual ring witness): no bounded analytic solution `(g_1, g_2)` satisfies
  `F_1 g_1 + F_2 g_2 = τ`, and `F_1, F_2` have no common zero.
-/

namespace R427

open Real Finset Complex

/-- Cayley map from the upper half-plane `ℍ` to the unit disk `𝔻`: `w(ζ) = (ζ - i)/(ζ + i)`. -/
noncomputable def cayleyToDisk (ζ : ℂ) : ℂ :=
  (ζ - Complex.I) / (ζ + Complex.I)

/-- Inverse Cayley map from `𝔻` to `ℍ`: `ζ(w) = i * (1 + w)/(1 - w)`. -/
noncomputable def cayleyToUHP (w : ℂ) : ℂ :=
  Complex.I * (1 + w) / (1 - w)

lemma cayleyToDisk_denom_ne_zero {ζ : ℂ} (hζ : 0 ≤ ζ.im) : ζ + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma cayleyToUHP_denom_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have : w = 1 := (sub_eq_zero.mp h).symm
  rw [this, norm_one] at hw
  exact lt_irrefl 1 hw

lemma cayleyToUHP_cayleyToDisk {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    cayleyToUHP (cayleyToDisk ζ) = ζ := by
  have hd : ζ + Complex.I ≠ 0 := cayleyToDisk_denom_ne_zero hζ
  unfold cayleyToUHP cayleyToDisk
  have h1 : 1 - (ζ - Complex.I) / (ζ + Complex.I) = 2 * Complex.I / (ζ + Complex.I) := by
    field_simp; ring
  have h2 : 1 + (ζ - Complex.I) / (ζ + Complex.I) = 2 * ζ / (ζ + Complex.I) := by
    field_simp; ring
  rw [h1, h2]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp; ring

lemma cayleyToDisk_cayleyToUHP {w : ℂ} (hw : ‖w‖ < 1) :
    cayleyToDisk (cayleyToUHP w) = w := by
  have hd : 1 - w ≠ 0 := cayleyToUHP_denom_ne_zero hw
  unfold cayleyToDisk cayleyToUHP
  have h1 : Complex.I * (1 + w) / (1 - w) - Complex.I = 2 * Complex.I * w / (1 - w) := by
    field_simp; ring
  have h2 : Complex.I * (1 + w) / (1 - w) + Complex.I = 2 * Complex.I / (1 - w) := by
    field_simp; ring
  rw [h1, h2]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp

/-- `cayleyToDisk` maps the closed upper half-plane into the closed unit disk,
and strictly into `𝔻` when `Im ζ > 0`. -/
lemma norm_cayleyToDisk_sq {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    ‖cayleyToDisk ζ‖ ^ 2 = (ζ.re ^ 2 + (ζ.im - 1) ^ 2) / (ζ.re ^ 2 + (ζ.im + 1) ^ 2) := by
  have hd : ζ + Complex.I ≠ 0 := cayleyToDisk_denom_ne_zero hζ
  unfold cayleyToDisk
  rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, sub_zero, add_zero]
  ring

lemma cayleyToDisk_norm_lt_one {ζ : ℂ} (hζ : 0 < ζ.im) : ‖cayleyToDisk ζ‖ < 1 := by
  have hsq : ‖cayleyToDisk ζ‖ ^ 2 < 1 := by
    rw [norm_cayleyToDisk_sq (le_of_lt hζ)]
    have hden : 0 < ζ.re ^ 2 + (ζ.im + 1) ^ 2 := by positivity
    rw [div_lt_one hden]
    nlinarith
  nlinarith [norm_nonneg (cayleyToDisk ζ)]

/-- `cayleyToUHP` maps the open unit disk `𝔻` into the upper half-plane `ℍ`. -/
lemma cayleyToUHP_im_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cayleyToUHP w).im := by
  have hd : 1 - w ≠ 0 := cayleyToUHP_denom_ne_zero hw
  have hsq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  unfold cayleyToUHP
  have hns : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hd
  rw [Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_add, sub_zero, zero_sub]
  have hsq' : w.re * w.re + w.im * w.im < 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at this
    linarith
  have : (1 + w.re) * (1 - w.re) / Complex.normSq (1 - w) -
      -w.im * -w.im / Complex.normSq (1 - w) =
      (1 - (w.re * w.re + w.im * w.im)) / Complex.normSq (1 - w) := by ring
  rw [this]
  exact div_pos (by linarith) hns

/-- Damping factor `h_B(ζ) = B / (B - i * ζ)` on `ℍ`. -/
noncomputable def dampH (B : ℝ) (ζ : ℂ) : ℂ :=
  (B : ℂ) / ((B : ℂ) - Complex.I * ζ)

lemma dampH_denom_re (B : ℝ) (ζ : ℂ) : ((B : ℂ) - Complex.I * ζ).re = B + ζ.im := by
  simp [Complex.mul_re]

lemma dampH_denom_im (B : ℝ) (ζ : ℂ) : ((B : ℂ) - Complex.I * ζ).im = -ζ.re := by
  simp [Complex.mul_im]

/-- For `B > 0` and `Im ζ ≥ 0`, `|h_B(ζ)| ≤ 1`. -/
lemma norm_dampH_le_one {B : ℝ} (hB : 0 < B) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    ‖dampH B ζ‖ ≤ 1 := by
  unfold dampH
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  have hre : ((B : ℂ) - Complex.I * ζ).re = B + ζ.im := dampH_denom_re B ζ
  have hdenom_ge : B ≤ ‖(B : ℂ) - Complex.I * ζ‖ := by
    calc B ≤ B + ζ.im := by linarith
      _ = ((B : ℂ) - Complex.I * ζ).re := hre.symm
      _ ≤ ‖(B : ℂ) - Complex.I * ζ‖ := Complex.re_le_norm _
  exact (div_le_one (lt_of_lt_of_le hB hdenom_ge)).mpr hdenom_ge

/-- Finite product stability bound: if `0 ≤ a_k ≤ 1` for all `k ∈ S`, then
`1 - ∑ k ∈ S, a_k ≤ ∏ k ∈ S, (1 - a_k)`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ k ∈ S, 0 ≤ a k) (ha1 : ∀ k ∈ S, a k ≤ 1) :
    1 - ∑ k ∈ S, a k ≤ ∏ k ∈ S, (1 - a k) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (mem_insert_self x s)
    have ihs : 1 - ∑ k ∈ s, a k ≤ ∏ k ∈ s, (1 - a k) :=
      ih (fun k hk => ha0 k (mem_insert_of_mem hk)) (fun k hk => ha1 k (mem_insert_of_mem hk))
    have hsum_nonneg : 0 ≤ ∑ k ∈ s, a k := sum_nonneg (fun k hk => ha0 k (mem_insert_of_mem hk))
    nlinarith

/-- Tail tolerance `d_k = 2^{-(k+10)}` from (5.1). -/
noncomputable def tailTol (k : ℕ) : ℝ := (2 : ℝ) ^ (-(k + 10 : ℤ))

lemma tailTol_nonneg (k : ℕ) : 0 ≤ tailTol k := by
  unfold tailTol; positivity

lemma tailTol_sum_le (K : ℕ) : ∑ k ∈ range K, tailTol k < 0.01 := by
  have hgeom : ∑ k ∈ range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    rw [show ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K) by ring]
    linarith
  have heq : ∑ k ∈ range K, tailTol k =
      (1 / 1024 : ℝ) * ∑ k ∈ range K, (1 / 2 : ℝ) ^ k := by
    rw [mul_sum]
    apply sum_congr rfl; intro k _
    unfold tailTol
    rw [show (-(k + 10 : ℤ)) = (-10 : ℤ) + (-(k : ℤ)) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_neg, zpow_natCast]
    norm_num
    rw [one_div_pow, one_div]
  rw [heq]
  linarith

/-- Global product lower bound outside all disks: `∏ (1 - d_k) > 0.99`. -/
lemma prod_one_sub_tailTol_gt (K : ℕ) :
    (0.99 : ℝ) < ∏ k ∈ range K, (1 - tailTol k) := by
  have h1 := one_sub_sum_le_prod_one_sub (range K) tailTol
    (fun k _ => tailTol_nonneg k)
    (fun k _ => by
      unfold tailTol
      have : (2 : ℝ) ^ (-(k + 10 : ℤ)) ≤ 1 := by
        apply zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      exact this)
  linarith [tailTol_sum_le K]

/-- Global pointwise inequality (5.4) outside all disks `D_k`:
if `‖F‖ ≥ 0.99` and `|T| ≤ (∑ d_k) * Φ(1/2) ≤ 0.01 * Φ(1/2)`, then `|T| ≤ Φ(‖F‖)`. -/
lemma global_pointwise_outside (ψ : MonotoneWeight) {normF absT : ℝ}
    (hF_ge : 0.99 ≤ normF) (hF_le : normF ≤ 1)
    (hT_le : absT ≤ 0.01 * Phi ψ (1 / 2)) :
    absT ≤ Phi ψ normF := by
  have hPhi_half_nonneg : 0 ≤ Phi ψ (1 / 2) := Phi_nonneg ψ (by norm_num) (by norm_num)
  have hPhi_mono : Phi ψ (1 / 2) ≤ Phi ψ normF :=
    Phi_mono ψ (by norm_num) (by linarith) hF_le
  linarith

/-- Global pointwise inequality (5.4) inside disk `D_k`:
- `‖F‖ ≥ 0.99 * ‖F_k‖ ≥ (1/2) * ‖F_k‖`,
- `‖F_k‖ ≥ μ_k`,
- local target `≤ (1/4) * Φ(‖F_k‖ / 2)` (by Lemma 3.1),
- foreign targets `≤ (1/4) * Φ(μ_k / 2)` (by (5.2)).
Then `|T| ≤ Φ(‖F‖)`. -/
lemma global_pointwise_inside (ψ : MonotoneWeight)
    {normF normFk muK localT foreignT : ℝ}
    (hmu_pos : 0 ≤ muK) (hmu_le : muK ≤ normFk) (hFk_le : normFk ≤ 1)
    (hF_ge : 0.99 * normFk ≤ normF) (hF_le : normF ≤ 1)
    (hlocal : localT ≤ (1 / 4 : ℝ) * Phi ψ (normFk / 2))
    (hforeign : foreignT ≤ (1 / 4 : ℝ) * Phi ψ (muK / 2)) :
    localT + foreignT ≤ Phi ψ normF := by
  have h1 : Phi ψ (muK / 2) ≤ Phi ψ (normFk / 2) :=
    Phi_mono ψ (by linarith) (by linarith) (by linarith)
  have h2 : Phi ψ (normFk / 2) ≤ Phi ψ normF :=
    Phi_mono ψ (by linarith) (by linarith) hF_le
  have hnonneg : 0 ≤ Phi ψ (normFk / 2) := Phi_nonneg ψ (by linarith) (by linarith)
  linarith

/-- Foreign product error bound from (5.2): for `0 ≤ x ≤ η ≤ 0.01`, `exp(x) - 1 ≤ 2 * x`.
Applied to `x = ∑_{ℓ ≠ k} 2^{-ℓ-2} η_k ≤ η_k / 2`, this yields `exp(x) - 1 ≤ η_k`. -/
lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 0.01) :
    Real.exp x - 1 ≤ 2 * x := by
  -- From `Real.add_one_le_exp (-x)` applied to `1 - x ≤ exp(-x)` gives `exp(x) ≤ 1 / (1 - x) ≤ 1 + 2x`
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hpos : 0 < 1 - x := by linarith
  have h2 : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ hpos]
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos x))
      _ = Real.exp (x + -x) := (Real.exp_add x (-x)).symm
      _ = 1 := by simp
  have h3 : 1 / (1 - x) - 1 ≤ 2 * x := by
    rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    nlinarith
  linarith


/-- Correct conditional final assembly: all three input functions are genuinely
bounded analytic; the row norm is derived, not overridable; the excluded
solutions are precisely bounded analytic pairs. The remaining construction
of actual gluing functions and ring witnesses is NOT discharged by this result. -/
theorem assemble_analytic_counterexample_of_actual_ring_witness
    (ψ : MonotoneWeight) {f1 f2 tau : ℂ → ℂ}
    (hf1 : IsHInfinity f1) (hf2 : IsHInfinity f2) (htau : IsHInfinity tau)
    (hnorm : ∀ z ∈ unitDisk, rowNorm f1 f2 z ≤ 1)
    (hpoint : ∀ z ∈ unitDisk, ‖tau z‖ ≤ Phi ψ (rowNorm f1 f2 z))
    (hnz : ∀ z ∈ unitDisk, f1 z ≠ 0 ∨ f2 z ≠ 0)
    (W : ActualRingWitness f1 f2 tau) :
    AnalyticCounterexample ψ f1 f2 tau :=
  ⟨hf1, hf2, htau, hnorm, hpoint, hnz,
    no_analyticBezout_of_actual_ring_witness hf1.1 hf2.1 W⟩

end R427
