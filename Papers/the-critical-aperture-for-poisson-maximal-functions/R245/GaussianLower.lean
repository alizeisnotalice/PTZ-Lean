import Mathlib
import R245.Subcaloric

/-!
# R245: Gaussian Lower Bounds (Section 5)

This module formalizes Section 5 of *Aperture Thresholds for Gaussian Heat Square Functions*
(Peng, Tang, Zheng):
- The exact exponent `E(d, p, λ, t, R) = -(d/2)(log(1 + 2t) + log(1 + ct)) + R(1 - 1/(1 + ct))`
  where `c = 2 + 4λ`.
- Exact first and second derivatives `E'(t, R)` and `E''(t, R)`.
- At the critical aperture `λ = λ_*(p)`:
  - `c = 2p / (2 - p)` and `c * (1/p - 1/2) = 1`.
  - Uniform lower bound `E(t, R) ≥ -C_p` on the Gaussian shell `|R - d/p| ≤ (4/p)√d`
    and `0 ≤ t ≤ d^{-1/2}`.
  - Integral lower bound `∫₀^{d^{-1/2}} exp(E(t, R)) * (R / v^2) dt ≥ c_p √d`.
  - Resulting ratio bound `‖S_{λ_*} f_d‖_p / ‖f_d‖_p ≥ c'_p d^{1/4}`.
- In the supercritical case `λ > λ_*(p)`:
  - `E(t, R) = d L(t) + (R - d/p)(1 - 1/v)` with `L(0) = 0` and `L'(0) = c(1/p - 1/2) - 1 > 0`.
  - Existence of `0 < t₀ < t₁` and `α > 0` with `L(t) ≥ α` on `[t₀, t₁]`.
  - Exponential lower bound `∫_{t₀}^{t₁} exp(E(t, R)) * (R / v^2) dt ≥ c_{p,λ} exp(c'_{p,λ} d)`
    for all sufficiently large `d`.
-/

namespace R245

open Real Set MeasureTheory Filter Topology

/-- Auxiliary parameter `c(λ) = 2 + 4λ`. -/
def cParam (lam : ℝ) : ℝ := 2 + 4 * lam

/-- Exponent `E(d, p, λ, t, R)` in Eq. (7). -/
noncomputable def exponent (d p lam t R : ℝ) : ℝ :=
  -(d / 2) * (Real.log (1 + 2 * t) + Real.log (1 + cParam lam * t)) +
    R * (1 - 1 / (1 + cParam lam * t))

/-- First derivative `E'(d, λ, t, R)` with respect to `t`. -/
noncomputable def exponentDeriv (d lam t R : ℝ) : ℝ :=
  -(d / 2) * (2 / (1 + 2 * t) + cParam lam / (1 + cParam lam * t)) +
    R * cParam lam / (1 + cParam lam * t) ^ 2

/-- Second derivative `E''(d, λ, t, R)` with respect to `t`. -/
noncomputable def exponentDeriv2 (d lam t R : ℝ) : ℝ :=
  (d / 2) * (4 / (1 + 2 * t) ^ 2 + (cParam lam) ^ 2 / (1 + cParam lam * t) ^ 2) -
    2 * (cParam lam) ^ 2 * R / (1 + cParam lam * t) ^ 3

/-- Leading normalized function `L(p, λ, t)` in the supercritical decomposition. -/
noncomputable def L_func (p lam t : ℝ) : ℝ :=
  -(1 / 2) * (Real.log (1 + 2 * t) + Real.log (1 + cParam lam * t)) +
    (1 / p) * (1 - 1 / (1 + cParam lam * t))

lemma cParam_pos {lam : ℝ} (hlam : 0 ≤ lam) : 0 < cParam lam := by
  unfold cParam; linarith

/-- At equality `λ = λ_*(p)`, `c = 2p / (2 - p)`. -/
lemma critical_c {p : ℝ} (hp2 : p < 2) :
    cParam (lambdaStar p) = 2 * p / (2 - p) := by
  unfold cParam lambdaStar
  have h2p : 2 - p ≠ 0 := by linarith
  field_simp [h2p]
  ring

/-- At equality `λ = λ_*(p)`, `c * (1/p - 1/2) = 1`. -/
lemma critical_c_identity {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    cParam (lambdaStar p) * (1 / p - 1 / 2) = 1 := by
  rw [critical_c hp2]
  have hp : p ≠ 0 := by linarith
  have h2p : 2 - p ≠ 0 := by linarith
  field_simp [hp, h2p]
  ring

lemma exponent_zero (d p lam R : ℝ) : exponent d p lam 0 R = 0 := by
  simp [exponent, cParam]

/-- Exact derivative of `t ↦ exponent d p lam t R` whenever `1 + 2t > 0` and `1 + ct > 0`. -/
lemma hasDerivAt_exponent {d p lam t R : ℝ}
    (hu : 0 < 1 + 2 * t) (hv : 0 < 1 + cParam lam * t) :
    HasDerivAt (fun s => exponent d p lam s R) (exponentDeriv d lam t R) t := by
  unfold exponent exponentDeriv
  have h1 : HasDerivAt (fun s => 1 + 2 * s) 2 t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul 2)
  have h2 : HasDerivAt (fun s => 1 + cParam lam * s) (cParam lam) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (cParam lam))
  have hlog1 : HasDerivAt (fun s => Real.log (1 + 2 * s)) (2 / (1 + 2 * t)) t := by
    simpa [div_eq_mul_inv] using h1.log (ne_of_gt hu)
  have hlog2 : HasDerivAt (fun s => Real.log (1 + cParam lam * s)) (cParam lam / (1 + cParam lam * t)) t := by
    simpa [div_eq_mul_inv] using h2.log (ne_of_gt hv)
  have hinv : HasDerivAt (fun s => 1 / (1 + cParam lam * s))
      (-(cParam lam) / (1 + cParam lam * t) ^ 2) t := by
    have h := h2.inv (ne_of_gt hv)
    simpa [one_div, neg_div] using h
  have hterm1 := (hlog1.add hlog2).const_mul (-(d / 2))
  have hterm2 := ((hasDerivAt_const t (1 : ℝ)).sub hinv).const_mul R
  convert hterm1.add hterm2 using 1
  ring

/-- At `λ = λ_*(p)`, `E'(0, R) = c * (R - d / p)`. -/
lemma hasDerivAt_exponent_zero_crit {d p R : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    HasDerivAt (fun s => exponent d p (lambdaStar p) s R)
      (cParam (lambdaStar p) * (R - d / p)) 0 := by
  have h := hasDerivAt_exponent (d := d) (p := p) (lam := lambdaStar p) (t := 0) (R := R)
    (by norm_num) (by norm_num)
  have heq : exponentDeriv d (lambdaStar p) 0 R = cParam (lambdaStar p) * (R - d / p) := by
    unfold exponentDeriv
    have hcid := critical_c_identity hp1 hp2
    have hp : p ≠ 0 := by linarith
    simp only [mul_zero, add_zero, div_one, one_pow]
    have hsub : cParam (lambdaStar p) / p = cParam (lambdaStar p) / 2 + 1 := by
      have : cParam (lambdaStar p) * (1 / p) - cParam (lambdaStar p) * (1 / 2) = 1 := by
        linarith [hcid]
      have : cParam (lambdaStar p) / p - cParam (lambdaStar p) / 2 = 1 := by
        simpa [div_eq_mul_inv] using this
      linarith
    calc -(d / 2) * (2 + cParam (lambdaStar p)) + R * cParam (lambdaStar p)
        = R * cParam (lambdaStar p) - d * (cParam (lambdaStar p) / 2 + 1) := by ring
      _ = R * cParam (lambdaStar p) - d * (cParam (lambdaStar p) / p) := by rw [← hsub]
      _ = cParam (lambdaStar p) * (R - d / p) := by ring
  rwa [heq] at h

/-- Exact second derivative `E''(t, R) = (d/2)(4/u^2 + c^2/v^2) - 2 c^2 R / v^3`. -/
lemma hasDerivAt_exponentDeriv {d lam t R : ℝ}
    (hu : 0 < 1 + 2 * t) (hv : 0 < 1 + cParam lam * t) :
    HasDerivAt (fun s => exponentDeriv d lam s R) (exponentDeriv2 d lam t R) t := by
  unfold exponentDeriv exponentDeriv2
  have h1 : HasDerivAt (fun s => 1 + 2 * s) 2 t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul 2)
  have h2 : HasDerivAt (fun s => 1 + cParam lam * s) (cParam lam) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (cParam lam))
  have h1i : HasDerivAt (fun s => 2 / (1 + 2 * s)) (-(4 / (1 + 2 * t) ^ 2)) t := by
    have h := (h1.inv (ne_of_gt hu)).const_mul 2
    convert h using 1
    · field_simp [ne_of_gt hu]; ring
  have h2i : HasDerivAt (fun s => cParam lam / (1 + cParam lam * s))
      (-(cParam lam ^ 2 / (1 + cParam lam * t) ^ 2)) t := by
    have h := (h2.inv (ne_of_gt hv)).const_mul (cParam lam)
    convert h using 1
    · field_simp [ne_of_gt hv]; ring
  have h2sq : HasDerivAt (fun s => (1 + cParam lam * s) ^ 2)
      (2 * (1 + cParam lam * t) * cParam lam) t := by
    simpa [pow_one] using h2.pow 2
  have h2sqi : HasDerivAt (fun s => R * cParam lam / (1 + cParam lam * s) ^ 2)
      (-(2 * cParam lam ^ 2 * R / (1 + cParam lam * t) ^ 3)) t := by
    have h := (h2sq.inv (ne_of_gt (pow_pos hv 2))).const_mul (R * cParam lam)
    convert h using 1
    · field_simp [ne_of_gt hv]; ring
  have hterm1 := (h1i.add h2i).const_mul (-(d / 2))
  convert hterm1.add h2sqi using 1
  ring

/-- On the shell `|R - d/p| ≤ (4/p)√d` with `d ≥ 64`, `d/(2p) ≤ R ≤ 2d/p`. -/
lemma shell_bounds {d p R : ℝ} (hp : 0 < p) (hd : 64 ≤ d)
    (hshell : |R - d / p| ≤ (4 / p) * Real.sqrt d) :
    d / (2 * p) ≤ R ∧ R ≤ 2 * d / p := by
  have hd_pos : 0 < d := by linarith
  have hsqrt_le : 4 * Real.sqrt d ≤ d / 2 := by
    have h8 : 8 ≤ Real.sqrt d := by
      have : (8 : ℝ) ^ 2 ≤ d := by norm_num; linarith
      exact Real.le_sqrt_of_sq_le this
    have hsq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (le_of_lt hd_pos)
    nlinarith
  have habs := abs_le.mp hshell
  have hbound : (4 / p) * Real.sqrt d ≤ d / (2 * p) := by
    have : 4 * Real.sqrt d / p ≤ (d / 2) / p := div_le_div_of_nonneg_right hsqrt_le (le_of_lt hp)
    calc (4 / p) * Real.sqrt d = 4 * Real.sqrt d / p := by ring
      _ ≤ (d / 2) / p := this
      _ = d / (2 * p) := by ring
  have hhalf : d / p - d / (2 * p) = d / (2 * p) := by field_simp [ne_of_gt hp]; ring
  have htwo : d / p + d / (2 * p) ≤ 2 * d / p := by
    have : 0 ≤ d / (2 * p) := by positivity
    have h1 : d / p + d / (2 * p) = 3 * d / (2 * p) := by field_simp [ne_of_gt hp]; ring
    have h2 : 2 * d / p = 4 * d / (2 * p) := by field_simp [ne_of_gt hp]; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  constructor <;> linarith

/-- Uniform lower bound on `E''(t, R)` for `t ≥ 0` and `0 ≤ R ≤ 2d/p`. -/
lemma exponentDeriv2_lower {d p lam t R : ℝ}
    (hd : 0 ≤ d) (hp : 0 < p) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hR_hi : R ≤ 2 * d / p) :
    -2 * (cParam lam) ^ 2 * (2 / p) * d ≤ exponentDeriv2 d lam t R := by
  unfold exponentDeriv2
  have hc_pos : 0 < cParam lam := cParam_pos hlam
  have hu1 : 1 ≤ 1 + 2 * t := by linarith
  have hv1 : 1 ≤ 1 + cParam lam * t := by nlinarith
  have hterm1 : 0 ≤ (d / 2) * (4 / (1 + 2 * t) ^ 2 + (cParam lam) ^ 2 / (1 + cParam lam * t) ^ 2) := by
    positivity
  have hterm2 : 2 * (cParam lam) ^ 2 * R / (1 + cParam lam * t) ^ 3 ≤
      2 * (cParam lam) ^ 2 * (2 * d / p) := by
    have hv3 : 1 ≤ (1 + cParam lam * t) ^ 3 := one_le_pow₀ hv1
    calc 2 * (cParam lam) ^ 2 * R / (1 + cParam lam * t) ^ 3
        ≤ 2 * (cParam lam) ^ 2 * (2 * d / p) / (1 + cParam lam * t) ^ 3 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hR_hi (by positivity))
            (by linarith)
      _ ≤ 2 * (cParam lam) ^ 2 * (2 * d / p) / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hv3
      _ = 2 * (cParam lam) ^ 2 * (2 * d / p) := div_one _
  have heq : 2 * (cParam lam) ^ 2 * (2 * d / p) = 2 * (cParam lam) ^ 2 * (2 / p) * d := by ring
  linarith

/-- Helper: if `f(0) = 0`, `f'(0) ≥ -A`, and `f''(s) ≥ -B` on `[0, t]`,
then `f(t) ≥ -A*t - (B/2)*t^2`. -/
lemma taylor_lower_bound {f f' : ℝ → ℝ} {t A B : ℝ}
    (ht : 0 ≤ t)
    (hf0 : f 0 = 0)
    (hf_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (f' s) s)
    (hf'_deriv : ∀ s ∈ Set.Icc 0 t, ∃ f''s, HasDerivAt f' f''s s ∧ -B ≤ f''s)
    (hf'0 : -A ≤ f' 0) :
    -A * t - (B / 2) * t ^ 2 ≤ f t := by
  let g : ℝ → ℝ := fun s => f s + A * s + (B / 2) * s ^ 2
  let g' : ℝ → ℝ := fun s => f' s + A + B * s
  have hg'_nonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ g' s := by
    intro s hs
    have hmono : MonotoneOn g' (Set.Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      · intro x hx
        have hx' : x ∈ Set.Icc 0 t := ⟨hx.1, le_trans hx.2 hs.2⟩
        rcases hf'_deriv x hx' with ⟨f''x, hf''x, _⟩
        have hgd : HasDerivAt g' (f''x + B) x := by
          have := (hf''x.add (hasDerivAt_const x A)).add ((hasDerivAt_id x).const_mul B)
          simpa [g'] using this
        exact hgd.continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Icc 0 t := ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hs.2⟩
        rcases hf'_deriv x hx' with ⟨f''x, hf''x, _⟩
        have hgd : HasDerivAt g' (f''x + B) x := by
          have := (hf''x.add (hasDerivAt_const x A)).add ((hasDerivAt_id x).const_mul B)
          simpa [g'] using this
        exact hgd.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Icc 0 t := ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hs.2⟩
        rcases hf'_deriv x hx' with ⟨f''x, hf''x, hB⟩
        have hgd : HasDerivAt g' (f''x + B) x := by
          have := (hf''x.add (hasDerivAt_const x A)).add ((hasDerivAt_id x).const_mul B)
          simpa [g'] using this
        rw [hgd.deriv]
        linarith
    have h0 : g' 0 ≤ g' s := hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hg'0 : 0 ≤ g' 0 := by dsimp [g']; linarith
    linarith
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro x hx
      have hgd : HasDerivAt g (g' x) x := by
        have h1 := (hf_deriv x hx).add ((hasDerivAt_id x).const_mul A)
        have h2 := ((hasDerivAt_pow 2 x).const_mul (B / 2))
        convert h1.add h2 using 1
        dsimp [g']; ring
      exact hgd.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Set.Icc 0 t := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hgd : HasDerivAt g (g' x) x := by
        have h1 := (hf_deriv x hx').add ((hasDerivAt_id x).const_mul A)
        have h2 := ((hasDerivAt_pow 2 x).const_mul (B / 2))
        convert h1.add h2 using 1
        dsimp [g']; ring
      exact hgd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Set.Icc 0 t := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hgd : HasDerivAt g (g' x) x := by
        have h1 := (hf_deriv x hx').add ((hasDerivAt_id x).const_mul A)
        have h2 := ((hasDerivAt_pow 2 x).const_mul (B / 2))
        convert h1.add h2 using 1
        dsimp [g']; ring
      rw [hgd.deriv]
      exact hg'_nonneg x hx'
  have h0 : g 0 ≤ g t := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at h0
  rw [hf0] at h0
  linarith

/-- Uniform critical exponent lower bound on the Gaussian shell:
for `1 < p < 2`, `d ≥ 64`, `|R - d/p| ≤ (4/p)√d`, and `0 ≤ t ≤ d^{-1/2}`,
`E(d, p, λ_*(p), t, R) ≥ -(c * (4/p) + c^2 * (2/p))`. -/
theorem critical_exponent_lower {d p t R : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hd : 64 ≤ d)
    (hshell : |R - d / p| ≤ (4 / p) * Real.sqrt d)
    (ht0 : 0 ≤ t) (ht1 : t ≤ d ^ (-(1 / 2 : ℝ))) :
    -(cParam (lambdaStar p) * (4 / p) + (cParam (lambdaStar p)) ^ 2 * (2 / p)) ≤
      exponent d p (lambdaStar p) t R := by
  let c := cParam (lambdaStar p)
  have hp_pos : 0 < p := by linarith
  have hd_pos : 0 < d := by linarith
  have hlam_nonneg : 0 ≤ lambdaStar p := le_of_lt (lambdaStar_pos hp1 hp2)
  have hc_pos : 0 < c := cParam_pos hlam_nonneg
  have hR_hi : R ≤ 2 * d / p := (shell_bounds hp_pos hd hshell).2
  let A := c * (4 / p) * Real.sqrt d
  let B := 2 * c ^ 2 * (2 / p) * d
  have hf'0 : -A ≤ exponentDeriv d (lambdaStar p) 0 R := by
    have h1 := hasDerivAt_exponent_zero_crit (d := d) (R := R) hp1 hp2
    have h2 := hasDerivAt_exponent (d := d) (p := p) (lam := lambdaStar p) (t := 0) (R := R)
      (by norm_num) (by norm_num)
    rw [h2.unique h1]
    have habs := (abs_le.mp hshell).1
    dsimp [A]
    nlinarith
  have htaylor : -A * t - (B / 2) * t ^ 2 ≤ exponent d p (lambdaStar p) t R := by
    apply taylor_lower_bound (f' := fun s => exponentDeriv d (lambdaStar p) s R) ht0
      (exponent_zero d p (lambdaStar p) R)
    · intro s hs
      exact hasDerivAt_exponent (by linarith [hs.1]) (by nlinarith [hs.1])
    · intro s hs
      refine ⟨exponentDeriv2 d (lambdaStar p) s R,
        hasDerivAt_exponentDeriv (by linarith [hs.1]) (by nlinarith [hs.1]), ?_⟩
      have h := exponentDeriv2_lower (d := d) (p := p) (lam := lambdaStar p) (t := s) (R := R)
        (le_of_lt hd_pos) hp_pos hlam_nonneg hs.1 hR_hi
      dsimp [B]
      linarith
    · exact hf'0
  have hsqrt_t : Real.sqrt d * t ≤ 1 := by
    have ht_inv : d ^ (-(1 / 2 : ℝ)) = (Real.sqrt d)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hd_pos), ← Real.sqrt_eq_rpow]
    rw [ht_inv] at ht1
    calc Real.sqrt d * t
        ≤ Real.sqrt d * (Real.sqrt d)⁻¹ := mul_le_mul_of_nonneg_left ht1 (Real.sqrt_nonneg d)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hd_pos))
  have hd_t2 : d * t ^ 2 ≤ 1 := by
    have hsq : (Real.sqrt d * t) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg d) ht0) hsqrt_t 2
    rw [mul_pow, Real.sq_sqrt (le_of_lt hd_pos), one_pow] at hsq
    exact hsq
  have hAt : A * t ≤ c * (4 / p) := by
    dsimp [A]
    have : c * (4 / p) * Real.sqrt d * t = c * (4 / p) * (Real.sqrt d * t) := by ring
    rw [this]
    calc c * (4 / p) * (Real.sqrt d * t)
        ≤ c * (4 / p) * 1 := mul_le_mul_of_nonneg_left hsqrt_t (by positivity)
      _ = c * (4 / p) := mul_one _
  have hBt2 : (B / 2) * t ^ 2 ≤ c ^ 2 * (2 / p) := by
    dsimp [B]
    have : 2 * c ^ 2 * (2 / p) * d / 2 * t ^ 2 = c ^ 2 * (2 / p) * (d * t ^ 2) := by ring
    rw [this]
    calc c ^ 2 * (2 / p) * (d * t ^ 2)
        ≤ c ^ 2 * (2 / p) * 1 := mul_le_mul_of_nonneg_left hd_t2 (by positivity)
      _ = c ^ 2 * (2 / p) := mul_one _
  linarith

/-- Bracket lower bound at the critical aperture on the shell for `0 ≤ t ≤ d^{-1/2}`. -/
lemma critical_bracket_lower {d p t R : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hd : 64 ≤ d)
    (hshell : |R - d / p| ≤ (4 / p) * Real.sqrt d)
    (ht0 : 0 ≤ t) (ht1 : t ≤ d ^ (-(1 / 2 : ℝ))) :
    let c := cParam (lambdaStar p)
    d / (2 * p * (1 + c) ^ 2) ≤ R / (1 + c * t) ^ 2 := by
  intro c
  have hp_pos : 0 < p := by linarith
  have hd_pos : 0 < d := by linarith
  have hc_pos : 0 < c := cParam_pos (le_of_lt (lambdaStar_pos hp1 hp2))
  have hR_lo : d / (2 * p) ≤ R := (shell_bounds hp_pos hd hshell).1
  have ht_le1 : t ≤ 1 := by
    have ht_inv : d ^ (-(1 / 2 : ℝ)) = (Real.sqrt d)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hd_pos), ← Real.sqrt_eq_rpow]
    have hsqrt_ge1 : 1 ≤ Real.sqrt d := by
      exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
    exact le_trans ht1 (by rw [ht_inv]; exact inv_le_one_of_one_le₀ hsqrt_ge1)
  have hv_le : (1 + c * t) ^ 2 ≤ (1 + c) ^ 2 :=
    pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2
  calc d / (2 * p * (1 + c) ^ 2)
      = (d / (2 * p)) / (1 + c) ^ 2 := by field_simp [ne_of_gt hp_pos]
    _ ≤ R / (1 + c) ^ 2 := div_le_div_of_nonneg_right hR_lo (by positivity)
    _ ≤ R / (1 + c * t) ^ 2 :=
        div_le_div_of_nonneg_left (le_trans (by positivity) hR_lo) (pow_pos (by nlinarith) 2) hv_le

/-- Critical integral lower bound (Section 5):
on the shell `|R - d/p| ≤ (4/p)√d` with `d ≥ 64`,
`∫₀^{d^{-1/2}} exp(E(t, R)) * (R / v^2) dt ≥ c_p * √d`. -/
theorem critical_integral_lower {d p R : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hd : 64 ≤ d)
    (hshell : |R - d / p| ≤ (4 / p) * Real.sqrt d) :
    let c := cParam (lambdaStar p)
    let C_p := c * (4 / p) + c ^ 2 * (2 / p)
    let c_p := Real.exp (-C_p) / (2 * p * (1 + c) ^ 2)
    c_p * Real.sqrt d ≤
      ∫ t in (0 : ℝ)..(d ^ (-(1 / 2 : ℝ))),
        Real.exp (exponent d p (lambdaStar p) t R) * (R / (1 + c * t) ^ 2) := by
  intro c C_p c_p
  have hd_pos : 0 < d := by linarith
  have hc_pos : 0 < c := cParam_pos (le_of_lt (lambdaStar_pos hp1 hp2))
  have hT_nonneg : 0 ≤ d ^ (-(1 / 2 : ℝ)) := rpow_nonneg (le_of_lt hd_pos) _
  have hconst_int : ∫ t in (0 : ℝ)..(d ^ (-(1 / 2 : ℝ))), (c_p * d) = c_p * Real.sqrt d := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h1 : d ^ (-(1 / 2 : ℝ)) * d = Real.sqrt d := by
      rw [Real.rpow_neg (le_of_lt hd_pos), ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (le_of_lt hd_pos)
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hd_pos)]
    calc d ^ (-(1 / 2 : ℝ)) * (c_p * d) = c_p * (d ^ (-(1 / 2 : ℝ)) * d) := by ring
      _ = c_p * Real.sqrt d := by rw [h1]
  rw [← hconst_int]
  apply intervalIntegral.integral_mono_on hT_nonneg intervalIntegrable_const
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT_nonneg]
    intro t ht
    have hv_ne : 1 + c * t ≠ 0 := by nlinarith [ht.1]
    have hc1 : ContinuousAt (fun s => exponent d p (lambdaStar p) s R) t :=
      (hasDerivAt_exponent (by linarith [ht.1]) (by nlinarith [ht.1])).continuousAt
    have hc2 : ContinuousAt (fun s => Real.exp (exponent d p (lambdaStar p) s R)) t :=
      Real.continuous_exp.continuousAt.comp hc1
    have hc3 : ContinuousAt (fun s => R / (1 + c * s) ^ 2) t :=
      continuousAt_const.div ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2)
        (pow_ne_zero 2 hv_ne)
    exact (hc2.mul hc3).continuousWithinAt
  · intro t ht
    have hE := critical_exponent_lower hp1 hp2 hd hshell ht.1 ht.2
    have hbr := critical_bracket_lower hp1 hp2 hd hshell ht.1 ht.2
    have hexp : Real.exp (-C_p) ≤ Real.exp (exponent d p (lambdaStar p) t R) :=
      Real.exp_le_exp.mpr hE
    have hbr_nonneg : 0 ≤ d / (2 * p * (1 + c) ^ 2) := by positivity
    calc c_p * d
        = Real.exp (-C_p) * (d / (2 * p * (1 + c) ^ 2)) := by dsimp [c_p]; ring
      _ ≤ Real.exp (exponent d p (lambdaStar p) t R) * (R / (1 + c * t) ^ 2) :=
          mul_le_mul hexp hbr hbr_nonneg (le_of_lt (Real.exp_pos _))

/-- Critical `L^p` norm ratio step:
from shell probability `≥ 7/8` and pointwise `S_{λ_*}^2 / f^2 ≥ c_p √d` on the shell,
derive `‖S_{λ_*} f_d‖_p / ‖f_d‖_p ≥ (7/8)^(1/p) * √c_p * d^(1/4)`. -/
theorem critical_ratio_lower {p d c_p ratio : ℝ}
    (hp : 0 < p) (hd : 0 < d) (hc_p : 0 < c_p) (hratio : 0 ≤ ratio)
    (hprob : (7 / 8 : ℝ) * (c_p * Real.sqrt d) ^ (p / 2) ≤ ratio ^ p) :
    (7 / 8 : ℝ) ^ (1 / p) * Real.sqrt c_p * d ^ (1 / 4 : ℝ) ≤ ratio := by
  have h1 := rpow_le_rpow (by positivity) hprob (show 0 ≤ 1 / p by positivity)
  have hlhs : ((7 / 8 : ℝ) * (c_p * Real.sqrt d) ^ (p / 2)) ^ (1 / p) =
      (7 / 8 : ℝ) ^ (1 / p) * Real.sqrt c_p * d ^ (1 / 4 : ℝ) := by
    rw [mul_rpow (by norm_num) (rpow_nonneg (by positivity) _),
        ← rpow_mul (by positivity),
        show p / 2 * (1 / p) = (1 / 2 : ℝ) by field_simp [ne_of_gt hp]; ring,
        mul_rpow (le_of_lt hc_p) (Real.sqrt_nonneg d),
        Real.sqrt_eq_rpow c_p,
        Real.sqrt_eq_rpow d,
        ← rpow_mul (le_of_lt hd)]
    norm_num
    ring
  have hrhs : (ratio ^ p) ^ (1 / p) = ratio := by
    rw [← rpow_mul hratio, mul_one_div_cancel (ne_of_gt hp), rpow_one]
  linarith [h1, hlhs, hrhs]

/-! ### Supercritical case `λ > λ_*(p)` -/

/-- Exact decomposition `E(d, p, λ, t, R) = d * L(p, λ, t) + (R - d/p) * (1 - 1/(1 + ct))`. -/
lemma exponent_decomp (d p lam t R : ℝ) :
    exponent d p lam t R =
      d * L_func p lam t + (R - d / p) * (1 - 1 / (1 + cParam lam * t)) := by
  unfold exponent L_func
  ring

lemma L_func_zero (p lam : ℝ) : L_func p lam 0 = 0 := by
  simp [L_func, cParam]

/-- Exact derivative of `L(p, λ, t)` at `t = 0`: `L'(0) = c(1/p - 1/2) - 1`. -/
lemma hasDerivAt_L_func_zero (p lam : ℝ) :
    HasDerivAt (L_func p lam) (cParam lam * (1 / p - 1 / 2) - 1) 0 := by
  have h := hasDerivAt_exponent (d := 1) (p := p) (lam := lam) (t := 0) (R := 1 / p)
    (by norm_num) (by norm_num)
  have heq : (fun s => exponent 1 p lam s (1 / p)) = L_func p lam := by
    ext s; unfold exponent L_func; ring
  have hval : exponentDeriv 1 lam 0 (1 / p) = cParam lam * (1 / p - 1 / 2) - 1 := by
    unfold exponentDeriv
    simp only [mul_zero, add_zero, div_one, one_pow]
    ring
  rwa [heq, hval] at h

/-- For `1 < p < 2` and `λ > λ_*(p)`, `L'(0) = c(1/p - 1/2) - 1 > 0`. -/
lemma L_func_deriv_zero_pos {p lam : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hlam : lambdaStar p < lam) :
    0 < cParam lam * (1 / p - 1 / 2) - 1 := by
  have hpos : 0 < 1 / p - 1 / 2 := by
    have : 0 < (2 - p) / (2 * p) := div_pos (by linarith) (by linarith)
    have heq : 1 / p - 1 / 2 = (2 - p) / (2 * p) := by
      have hp : p ≠ 0 := by linarith
      rw [div_sub_div 1 1 hp (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1 <;> ring
    rw [heq]; exact this
  have hclt : cParam (lambdaStar p) < cParam lam := by
    unfold cParam; linarith
  have hcrit : cParam (lambdaStar p) * (1 / p - 1 / 2) = 1 :=
    critical_c_identity hp1 hp2
  nlinarith

/-- In the supercritical range `λ > λ_*(p)`, there exist `0 < t₀ < t₁` and `α > 0`
such that `L(t) ≥ α` for all `t ∈ [t₀, t₁]`. -/
theorem exists_supercritical_interval {p lam : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hlam : lambdaStar p < lam) :
    ∃ t0 t1 α : ℝ, 0 < t0 ∧ t0 < t1 ∧ 0 < α ∧
      ∀ t ∈ Set.Icc t0 t1, α ≤ L_func p lam t := by
  have hderiv_pos : 0 < cParam lam * (1 / p - 1 / 2) - 1 :=
    L_func_deriv_zero_pos hp1 hp2 hlam
  have hderiv := hasDerivAt_L_func_zero p lam
  have hslope : Filter.Tendsto (fun t => (L_func p lam t - L_func p lam 0) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (cParam lam * (1 / p - 1 / 2) - 1)) := by
    have h := hderiv.tendsto_slope_zero_right
    have heq : (fun t : ℝ => t⁻¹ • (L_func p lam (0 + t) - L_func p lam 0)) =
        (fun t : ℝ => (L_func p lam t - L_func p lam 0) / t) := by
      ext t; simp [div_eq_inv_mul]
    rwa [heq] at h
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < (L_func p lam t - L_func p lam 0) / t :=
    hslope.eventually (Ioi_mem_nhds hderiv_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ_pos, hδ⟩
  let tstar := δ / 2
  have htstar_pos : 0 < tstar := by dsimp [tstar]; linarith
  have htstar_ball : dist tstar 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htstar_pos]
    dsimp [tstar]; linarith
  have hL_pos : 0 < L_func p lam tstar := by
    have h := hδ htstar_ball htstar_pos
    rw [L_func_zero, sub_zero] at h
    exact (div_pos_iff_of_pos_right htstar_pos).mp h
  let α := L_func p lam tstar / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hlam_nonneg : 0 ≤ lam := le_trans (le_of_lt (lambdaStar_pos hp1 hp2)) (le_of_lt hlam)
  have hc_pos : 0 < cParam lam := cParam_pos hlam_nonneg
  have hcont : ContinuousAt (L_func p lam) tstar := by
    have h := hasDerivAt_exponent (d := 1) (p := p) (lam := lam) (t := tstar) (R := 1 / p)
      (by linarith) (by nlinarith)
    have heq : (fun s => exponent 1 p lam s (1 / p)) = L_func p lam := by
      ext s; unfold exponent L_func; ring
    rw [heq] at h
    exact h.continuousAt
  have hev_cont : ∀ᶠ t in nhds tstar, α < L_func p lam t :=
    hcont.eventually (Ioi_mem_nhds (by dsimp [α]; linarith))
  rw [Metric.eventually_nhds_iff] at hev_cont
  rcases hev_cont with ⟨ε, hε_pos, hε⟩
  let η := min (ε / 2) (tstar / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  refine ⟨tstar - η, tstar + η, α, ?_, ?_, hα_pos, ?_⟩
  · have : η ≤ tstar / 2 := min_le_right _ _
    linarith
  · linarith
  · intro t ht
    have hdist : dist t tstar < ε := by
      rw [Real.dist_eq]
      have h1 : η ≤ ε / 2 := min_le_left _ _
      exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact le_of_lt (hε hdist)

/-- On the Gaussian shell and `[t₀, t₁]` where `L(t) ≥ α > 0`, for all sufficiently
large `d`, `E(d, p, λ, t, R) ≥ (α / 2) * d`. -/
theorem supercritical_exponent_lower {d p lam t R α : ℝ}
    (hp : 0 < p) (hlam : 0 ≤ lam) (hα : 0 < α) (ht0 : 0 ≤ t)
    (hL : α ≤ L_func p lam t)
    (hshell : |R - d / p| ≤ (4 / p) * Real.sqrt d)
    (hd_large : (8 / (p * α)) ^ 2 ≤ d) :
    (α / 2) * d ≤ exponent d p lam t R := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_large
  rw [exponent_decomp]
  have hc_pos : 0 < cParam lam := cParam_pos hlam
  have hv_ge1 : 1 ≤ 1 + cParam lam * t := by nlinarith
  have hfac_nonneg : 0 ≤ 1 - 1 / (1 + cParam lam * t) := by
    have : 1 / (1 + cParam lam * t) ≤ 1 := div_le_one_of_le₀ hv_ge1 (by linarith)
    linarith
  have hfac_le1 : 1 - 1 / (1 + cParam lam * t) ≤ 1 := by
    have : 0 ≤ 1 / (1 + cParam lam * t) := by positivity
    linarith
  have herr_abs : |(R - d / p) * (1 - 1 / (1 + cParam lam * t))| ≤ (4 / p) * Real.sqrt d := by
    rw [abs_mul, abs_of_nonneg hfac_nonneg]
    calc |R - d / p| * (1 - 1 / (1 + cParam lam * t))
        ≤ |R - d / p| * 1 := mul_le_mul_of_nonneg_left hfac_le1 (abs_nonneg _)
      _ = |R - d / p| := mul_one _
      _ ≤ (4 / p) * Real.sqrt d := hshell
  have herr_ge : -((4 / p) * Real.sqrt d) ≤ (R - d / p) * (1 - 1 / (1 + cParam lam * t)) :=
    (abs_le.mp herr_abs).1
  have hsqrt_le : (4 / p) * Real.sqrt d ≤ (α / 2) * d := by
    have h1 : 8 / (p * α) ≤ Real.sqrt d := Real.le_sqrt_of_sq_le hd_large
    have h2 : (8 / (p * α)) * Real.sqrt d ≤ d := by
      have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg d)
      rwa [Real.mul_self_sqrt (le_of_lt hd_pos)] at this
    have hpa : 0 < p * α := mul_pos hp hα
    have h3 : (4 / p) * Real.sqrt d = (α / 2) * ((8 / (p * α)) * Real.sqrt d) := by
      field_simp [ne_of_gt hp, ne_of_gt hα]
      ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hdL : α * d ≤ d * L_func p lam t := by
    have := mul_le_mul_of_nonneg_left hL (le_of_lt hd_pos)
    linarith
  linarith

/-- Supercritical exponential lower bound on the integral over `[t₀, t₁]`. -/
theorem supercritical_integral_lower {p lam : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hlam : lambdaStar p < lam) :
    ∃ (t0 t1 α D0 : ℝ), 0 < t0 ∧ t0 < t1 ∧ 0 < α ∧ 64 ≤ D0 ∧
      ∀ d R, D0 ≤ d → |R - d / p| ≤ (4 / p) * Real.sqrt d →
        ((t1 - t0) * d / (2 * p * (1 + cParam lam * t1) ^ 2)) * Real.exp ((α / 2) * d) ≤
          ∫ t in t0..t1, Real.exp (exponent d p lam t R) * (R / (1 + cParam lam * t) ^ 2) := by
  rcases exists_supercritical_interval hp1 hp2 hlam with ⟨t0, t1, α, ht0, ht01, hα, hL⟩
  let D0 := max 64 ((8 / (p * α)) ^ 2)
  refine ⟨t0, t1, α, D0, ht0, ht01, hα, le_max_left _ _, ?_⟩
  intro d R hd hshell
  have hp_pos : 0 < p := by linarith
  have hlam_nonneg : 0 ≤ lam := le_trans (le_of_lt (lambdaStar_pos hp1 hp2)) (le_of_lt hlam)
  have hc_pos : 0 < cParam lam := cParam_pos hlam_nonneg
  have hd64 : 64 ≤ d := le_trans (le_max_left _ _) hd
  have hd_large : (8 / (p * α)) ^ 2 ≤ d := le_trans (le_max_right _ _) hd
  have hR_lo : d / (2 * p) ≤ R := (shell_bounds hp_pos hd64 hshell).1
  let K := (d / (2 * p * (1 + cParam lam * t1) ^ 2)) * Real.exp ((α / 2) * d)
  have hconst_int : ∫ _ in t0..t1, K =
      ((t1 - t0) * d / (2 * p * (1 + cParam lam * t1) ^ 2)) * Real.exp ((α / 2) * d) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [K]; ring
  rw [← hconst_int]
  apply intervalIntegral.integral_mono_on (le_of_lt ht01) intervalIntegrable_const
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (le_of_lt ht01)]
    intro t ht
    have ht_nonneg : 0 ≤ t := le_trans (le_of_lt ht0) ht.1
    have hv_ne : 1 + cParam lam * t ≠ 0 := by nlinarith
    have hc1 : ContinuousAt (fun s => exponent d p lam s R) t :=
      (hasDerivAt_exponent (by linarith) (by nlinarith)).continuousAt
    have hc2 : ContinuousAt (fun s => Real.exp (exponent d p lam s R)) t :=
      Real.continuous_exp.continuousAt.comp hc1
    have hc3 : ContinuousAt (fun s => R / (1 + cParam lam * s) ^ 2) t :=
      continuousAt_const.div ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2)
        (pow_ne_zero 2 hv_ne)
    exact (hc2.mul hc3).continuousWithinAt
  · intro t ht
    have ht_nonneg : 0 ≤ t := le_trans (le_of_lt ht0) ht.1
    have hE := supercritical_exponent_lower hp_pos hlam_nonneg hα ht_nonneg
      (hL t ht) hshell hd_large
    have hexp : Real.exp ((α / 2) * d) ≤ Real.exp (exponent d p lam t R) :=
      Real.exp_le_exp.mpr hE
    have hv_le : (1 + cParam lam * t) ^ 2 ≤ (1 + cParam lam * t1) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) (by nlinarith [ht.2]) 2
    have hbr : d / (2 * p * (1 + cParam lam * t1) ^ 2) ≤ R / (1 + cParam lam * t) ^ 2 := by
      calc d / (2 * p * (1 + cParam lam * t1) ^ 2)
          = (d / (2 * p)) / (1 + cParam lam * t1) ^ 2 := by field_simp [ne_of_gt hp_pos]
        _ ≤ R / (1 + cParam lam * t1) ^ 2 := div_le_div_of_nonneg_right hR_lo (by positivity)
        _ ≤ R / (1 + cParam lam * t) ^ 2 :=
            div_le_div_of_nonneg_left (le_trans (by positivity) hR_lo) (pow_pos (by nlinarith) 2) hv_le
    calc K
        = Real.exp ((α / 2) * d) * (d / (2 * p * (1 + cParam lam * t1) ^ 2)) := by
          dsimp [K]; ring
      _ ≤ Real.exp (exponent d p lam t R) * (R / (1 + cParam lam * t) ^ 2) :=
          mul_le_mul hexp hbr (by positivity) (le_of_lt (Real.exp_pos _))

end R245
