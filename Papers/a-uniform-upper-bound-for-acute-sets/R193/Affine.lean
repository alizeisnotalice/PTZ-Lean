import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace R193

open Real Filter Topology

/-! ### Key hyperbolic convexity inequality (Section 4, eq. 4.3) -/

private lemma hasDerivAt_sinh' (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h := (h1.sub h2).div_const 2
  have heq : (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2) = Real.sinh :=
    funext fun t => (Real.sinh_eq t).symm
  rw [heq] at h
  convert h using 1
  rw [Real.cosh_eq]
  ring

private lemma hasDerivAt_cosh' (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h := (h1.add h2).div_const 2
  have heq : (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2) = Real.cosh :=
    funext fun t => (Real.cosh_eq t).symm
  rw [heq] at h
  convert h using 1
  rw [Real.sinh_eq]
  ring

/-- `cosh` is monotone increasing on `[0, ∞)`. -/
lemma cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  have hmono : MonotoneOn Real.cosh (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      Real.continuous_cosh.continuousOn
      (fun x _ => (hasDerivAt_cosh' x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hasDerivAt_cosh' x).deriv]
        exact Real.sinh_nonneg_iff.mpr (by
          rw [interior_Ici] at hx
          exact le_of_lt hx))
  exact hmono ha (ha.trans hab) hab

/-- For `0 ≤ θ ≤ 1` and `y ≥ 0`, `sinh(θ * y) ≤ θ * sinh(y)`. -/
lemma sinh_mul_le_mul_sinh {θ y : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hy : 0 ≤ y) :
    Real.sinh (θ * y) ≤ θ * Real.sinh y := by
  let g : ℝ → ℝ := fun z => θ * Real.sinh z - Real.sinh (θ * z)
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (by fun_prop : Continuous g).continuousOn
    · intro z _
      have hd1 : HasDerivAt (fun z => θ * Real.sinh z) (θ * Real.cosh z) z :=
        (hasDerivAt_sinh' z).const_mul θ
      have hd2 : HasDerivAt (fun z => Real.sinh (θ * z)) (Real.cosh (θ * z) * θ) z :=
        (hasDerivAt_sinh' (θ * z)).comp z (by simpa using (hasDerivAt_id z).const_mul θ)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : 0 ≤ z := le_of_lt hz
      have hd1 : HasDerivAt (fun z => θ * Real.sinh z) (θ * Real.cosh z) z :=
        (hasDerivAt_sinh' z).const_mul θ
      have hd2 : HasDerivAt (fun z => Real.sinh (θ * z)) (Real.cosh (θ * z) * θ) z :=
        (hasDerivAt_sinh' (θ * z)).comp z (by simpa using (hasDerivAt_id z).const_mul θ)
      rw [(hd1.sub hd2).deriv]
      have hcosh : Real.cosh (θ * z) ≤ Real.cosh z :=
        cosh_mono_nonneg (mul_nonneg hθ0 hz0) (by nlinarith)
      nlinarith
  have hle : g 0 ≤ g y := hmono Set.left_mem_Ici hy hy
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

/-- For `y ≥ 0`, `y ≤ sinh(y)` (the `θ ↓ 0` limit of the hyperbolic convexity inequality). -/
lemma id_le_sinh {y : ℝ} (hy : 0 ≤ y) : y ≤ Real.sinh y := by
  let g : ℝ → ℝ := fun z => Real.sinh z - z
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun z _ => ((hasDerivAt_sinh' z).sub (hasDerivAt_id z)).differentiableAt.differentiableWithinAt) ?_
    intro z _
    have hd : HasDerivAt g (Real.cosh z - 1) z :=
      (hasDerivAt_sinh' z).sub (hasDerivAt_id z)
    rw [hd.deriv]
    linarith [Real.one_le_cosh z]
  have hle : g 0 ≤ g y := hmono Set.left_mem_Ici hy hy
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

/-- Key Section 4 inequality: for `0 < θ ≤ 1` and `x > 0`,
`(θ^2 * sinh(x/2)^2) / sinh(θ * x / 2)^2 ≥ 1`. -/
theorem hyperbolic_convexity_ge_one {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) :
    1 ≤ (θ ^ 2 * (Real.sinh (x / 2)) ^ 2) / (Real.sinh (θ * x / 2)) ^ 2 := by
  have hy : 0 < x / 2 := by linarith
  have hθy : 0 < θ * x / 2 := by positivity
  have hsinh_pos : 0 < Real.sinh (θ * x / 2) := Real.sinh_pos_iff.mpr hθy
  have hle : Real.sinh (θ * x / 2) ≤ θ * Real.sinh (x / 2) := by
    have h := sinh_mul_le_mul_sinh (le_of_lt hθ0) hθ1 (le_of_lt hy)
    rwa [show θ * (x / 2) = θ * x / 2 by ring] at h
  rw [one_le_div (pow_pos hsinh_pos 2)]
  calc
    (Real.sinh (θ * x / 2)) ^ 2
        ≤ (θ * Real.sinh (x / 2)) ^ 2 := by
            gcongr
    _ = θ ^ 2 * (Real.sinh (x / 2)) ^ 2 := by ring

/-- Limit at `θ = 0`: for `x > 0`, `sinh(x/2)^2 / (x/2)^2 ≥ 1`. -/
theorem hyperbolic_limit_ge_one {x : ℝ} (hx : 0 < x) :
    1 ≤ (Real.sinh (x / 2)) ^ 2 / (x / 2) ^ 2 := by
  have hy : 0 < x / 2 := by linarith
  rw [one_le_div (pow_pos hy 2)]
  have h := id_le_sinh (le_of_lt hy)
  gcongr

/-! ### Monotonicity of the two subtracted terms in `M'(t) / (r * p^r * p')` -/

/-- First subtracted term: `b ↦ b * (1 + 2 * b * w)^(r - 1)` has strictly positive derivative
`(1 + 2 * b * w)^(r - 2) * (1 + 2 * r * b * w) > 0` for `b > 0`, `w ≥ 0`, `r > 0`. -/
theorem hasDerivAt_first_term {b w r : ℝ} (hb : 0 < b) (hw : 0 ≤ w) :
    HasDerivAt (fun s : ℝ => s * (1 + 2 * s * w) ^ (r - 1))
      ((1 + 2 * b * w) ^ (r - 2) * (1 + 2 * r * b * w)) b := by
  have hU_pos : 0 < 1 + 2 * b * w := by nlinarith
  have hlin : HasDerivAt (fun s : ℝ => 1 + 2 * s * w) (2 * w) b := by
    have h1 : HasDerivAt (fun s : ℝ => s * (2 * w)) (1 * (2 * w)) b :=
      (hasDerivAt_id b).mul_const (2 * w)
    have h2 : HasDerivAt (fun s : ℝ => 1 + s * (2 * w)) (2 * w) b := by
      simpa using h1.const_add 1
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by ring)
  have hpow : HasDerivAt (fun s : ℝ => (1 + 2 * s * w) ^ (r - 1))
      ((r - 1) * (1 + 2 * b * w) ^ (r - 2) * (2 * w)) b := by
    have h := hlin.rpow_const (p := r - 1) (Or.inl (ne_of_gt hU_pos))
    convert h using 1
    rw [show r - 1 - 1 = r - 2 by ring]
    ring
  have hprod := (hasDerivAt_id b).mul hpow
  convert hprod using 1
  have hsplit : (1 + 2 * b * w) ^ (r - 1) = (1 + 2 * b * w) ^ (r - 2) * (1 + 2 * b * w) := by
    rw [← Real.rpow_add_one (ne_of_gt hU_pos)]
    congr 1
    ring
  rw [hsplit]
  dsimp only [id]
  ring

theorem first_term_strictMonoOn {w r : ℝ} (hw : 0 ≤ w) (hr : 0 < r) :
    StrictMonoOn (fun b : ℝ => b * (1 + 2 * b * w) ^ (r - 1)) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro b hb
    exact (hasDerivAt_first_term hb hw).continuousAt.continuousWithinAt
  · intro b hb
    rw [interior_Ioi] at hb
    have hb0 : 0 < b := hb
    rw [(hasDerivAt_first_term hb0 hw).deriv]
    have hU_pos : 0 < 1 + 2 * b * w := by nlinarith
    have hfac : 0 < 1 + 2 * r * b * w := by
      have : 0 ≤ 2 * r * b * w := by positivity
      linarith
    exact mul_pos (Real.rpow_pos_of_pos hU_pos (r - 2)) hfac

/-- Derivative of `c(b) = exp(-1/b) / (1 - exp(-1/b))` for the exponential case (`θ = 0`)
satisfies `0 < c'(b) ≤ 1`, so `D(b) = b - c(b)` is nondecreasing in `b`. -/
theorem dc_db_exp_le_one {b : ℝ} (hb : 0 < b) :
    let S := Real.exp (-1 / b)
    S / (b ^ 2 * (1 - S) ^ 2) ≤ 1 := by
  intro S
  have hx : 0 < 1 / b := by positivity
  have hS_pos : 0 < S := Real.exp_pos _
  have hS_lt1 : S < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show (-1 : ℝ) / b = -(1 / b) by ring]; linarith)
  have hsinh_eq : 1 - S = 2 * Real.exp (-(1 / b) / 2) * Real.sinh ((1 / b) / 2) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(1 / b) / 2) * Real.exp ((1 / b) / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h2 : Real.exp (-(1 / b) / 2) * Real.exp (-((1 / b) / 2)) = S := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hsq : S / (b ^ 2 * (1 - S) ^ 2) =
      ((1 / b) / 2) ^ 2 / (Real.sinh ((1 / b) / 2)) ^ 2 := by
    rw [hsinh_eq]
    have hS_sq : (Real.exp (-(1 / b) / 2)) ^ 2 = S := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hsinh_ne : Real.sinh ((1 / b) / 2) ≠ 0 :=
      ne_of_gt (Real.sinh_pos_iff.mpr (by linarith))
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have he_ne : Real.exp (-(1 / b) / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp
    rw [← hS_sq]
    ring
  rw [hsq]
  have hy : 0 < (1 / b) / 2 := by linarith
  have hsinh_pos : 0 < Real.sinh ((1 / b) / 2) := Real.sinh_pos_iff.mpr hy
  rw [div_le_one (pow_pos hsinh_pos 2)]
  gcongr
  exact id_le_sinh (le_of_lt hy)

/-- Derivative bound for `c(b)` in the simplex case (`0 < θ ≤ 1`, `b > 0`,
`S = (b / (b + θ))^(1/θ)`): `S / (b * (b + θ) * (1 - S)^2) ≤ 1`. -/
theorem dc_db_simplex_le_one {θ b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hb : 0 < b) :
    let S := (b / (b + θ)) ^ (1 / θ)
    S / (b * (b + θ) * (1 - S) ^ 2) ≤ 1 := by
  intro S
  have hbt : 0 < b + θ := by linarith
  have hratio_pos : 0 < b / (b + θ) := div_pos hb hbt
  have hratio_lt1 : b / (b + θ) < 1 := (div_lt_one hbt).mpr (by linarith)
  set x : ℝ := -Real.log S
  have hx_pos : 0 < x := by
    have hS_pos : 0 < S := Real.rpow_pos_of_pos hratio_pos _
    have hS_lt1 : S < 1 := Real.rpow_lt_one (le_of_lt hratio_pos) hratio_lt1 (by positivity)
    exact neg_pos.mpr (Real.log_neg hS_pos hS_lt1)
  have hS_eq : S = Real.exp (-x) := by
    have hS_pos : 0 < S := Real.rpow_pos_of_pos hratio_pos _
    simp [x, Real.exp_log hS_pos]
  have hθx_eq : Real.exp (-(θ * x)) = b / (b + θ) := by
    have hlogS : Real.log S = (1 / θ) * Real.log (b / (b + θ)) :=
      Real.log_rpow hratio_pos (1 / θ)
    have hneg : -(θ * x) = Real.log (b / (b + θ)) := by
      simp only [x, hlogS]
      field_simp
    rw [hneg, Real.exp_log hratio_pos]
  have h1S : 1 - S = 2 * Real.exp (-x / 2) * Real.sinh (x / 2) := by
    rw [hS_eq, Real.sinh_eq]
    have h1 : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h2 : Real.exp (-x / 2) * Real.exp (-(x / 2)) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hθ_sinh : θ / (b + θ) = 2 * Real.exp (-(θ * x) / 2) * Real.sinh (θ * x / 2) := by
    have hsub : 1 - b / (b + θ) = θ / (b + θ) := by field_simp
    rw [← hsub, ← hθx_eq, Real.sinh_eq]
    have h1 : Real.exp (-(θ * x) / 2) * Real.exp (θ * x / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h2 : Real.exp (-(θ * x) / 2) * Real.exp (-(θ * x / 2)) = Real.exp (-(θ * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hbbt : θ ^ 2 / (b * (b + θ)) = 4 * (Real.sinh (θ * x / 2)) ^ 2 := by
    have hmul : (θ / (b + θ)) ^ 2 / (b / (b + θ)) = θ ^ 2 / (b * (b + θ)) := by
      field_simp; ring
    rw [← hmul, hθ_sinh, ← hθx_eq]
    have he_sq : (Real.exp (-(θ * x) / 2)) ^ 2 = Real.exp (-(θ * x)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he_ne : Real.exp (-(θ * x)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rw [show (2 * Real.exp (-(θ * x) / 2) * Real.sinh (θ * x / 2)) ^ 2 =
        4 * (Real.exp (-(θ * x) / 2)) ^ 2 * (Real.sinh (θ * x / 2)) ^ 2 by ring,
        he_sq]
    field_simp; ring
  have hratio_id : S / (b * (b + θ) * (1 - S) ^ 2) =
      (Real.sinh (θ * x / 2)) ^ 2 / (θ ^ 2 * (Real.sinh (x / 2)) ^ 2) := by
    have h1 : S / (1 - S) ^ 2 = 1 / (4 * (Real.sinh (x / 2)) ^ 2) := by
      rw [h1S, hS_eq]
      have he_sq : (Real.exp (-x / 2)) ^ 2 = Real.exp (-x) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he_ne : Real.exp (-x) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hs_ne : Real.sinh (x / 2) ≠ 0 :=
        ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
      rw [show (2 * Real.exp (-x / 2) * Real.sinh (x / 2)) ^ 2 =
          4 * (Real.exp (-x / 2)) ^ 2 * (Real.sinh (x / 2)) ^ 2 by ring,
          he_sq]
      field_simp; ring
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
    calc
      S / (b * (b + θ) * (1 - S) ^ 2)
          = (1 / θ ^ 2) * (θ ^ 2 / (b * (b + θ))) * (S / (1 - S) ^ 2) := by
              field_simp
      _ = (1 / θ ^ 2) * (4 * (Real.sinh (θ * x / 2)) ^ 2) *
            (1 / (4 * (Real.sinh (x / 2)) ^ 2)) := by
              rw [hbbt, h1]
      _ = (Real.sinh (θ * x / 2)) ^ 2 / (θ ^ 2 * (Real.sinh (x / 2)) ^ 2) := by
              field_simp; ring
  rw [hratio_id]
  have hconv := hyperbolic_convexity_ge_one hθ0 hθ1 hx_pos
  have hden_pos : 0 < (Real.sinh (θ * x / 2)) ^ 2 :=
    pow_pos (Real.sinh_pos_iff.mpr (by positivity)) 2
  have hnum_pos : 0 < θ ^ 2 * (Real.sinh (x / 2)) ^ 2 :=
    mul_pos (pow_pos hθ0 2) (pow_pos (Real.sinh_pos_iff.mpr (by positivity)) 2)
  rw [div_le_one hnum_pos]
  rw [one_le_div hden_pos] at hconv
  exact hconv

/-! ### Derivative formula and endpoint maximum principle (Section 4) -/

/-- Exact algebraic rearrangement of eq. (4.2) in Section 4:
`1 + c * E[U^r] - b * E[U^{r-1} * (U + 1)] = 1 - b * E[U^{r-1}] - (b - c) * E[U^r]`. -/
lemma affine_deriv_identity (b c E_Urm1 E_Ur : ℝ) :
    1 + c * E_Ur - b * (E_Ur + E_Urm1) = 1 - b * E_Urm1 - (b - c) * E_Ur := by
  ring

/-- Endpoint maximum principle: if `M` is continuous on `[a, d]`, differentiable on `(a, d)`,
and its derivative can change sign only from negative to positive
(`t₁ < t₂ → M'(t₁) ≥ 0 → M'(t₂) ≥ 0`), then `M(t) ≤ max (M a) (M d)` for all `t ∈ [a, d]`. -/
theorem endpoint_max_of_sign_change {M : ℝ → ℝ} {a d : ℝ}
    (hcont : ContinuousOn M (Set.Icc a d))
    (hdiff : DifferentiableOn ℝ M (Set.Ioo a d))
    (hsign : ∀ t₁ ∈ Set.Ioo a d, ∀ t₂ ∈ Set.Ioo a d,
      t₁ < t₂ → 0 ≤ deriv M t₁ → 0 ≤ deriv M t₂) :
    ∀ t ∈ Set.Icc a d, M t ≤ max (M a) (M d) := by
  intro t ht
  by_contra hgt
  push_neg at hgt
  have hgt_a : M a < M t := lt_of_le_of_lt (le_max_left _ _) hgt
  have hgt_d : M d < M t := lt_of_le_of_lt (le_max_right _ _) hgt
  have hat : a < t := by
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · exact absurd hgt_a (lt_irrefl _)
    · exact h
  have htd : t < d := by
    rcases eq_or_lt_of_le ht.2 with rfl | h
    · exact absurd hgt_d (lt_irrefl _)
    · exact h
  have h1 : ∃ ξ₁ ∈ Set.Ioo a t, deriv M ξ₁ = (M t - M a) / (t - a) :=
    exists_deriv_eq_slope M hat
      (hcont.mono (Set.Icc_subset_Icc le_rfl (le_of_lt htd)))
      (hdiff.mono (Set.Ioo_subset_Ioo le_rfl (le_of_lt htd)))
  have h2 : ∃ ξ₂ ∈ Set.Ioo t d, deriv M ξ₂ = (M d - M t) / (d - t) :=
    exists_deriv_eq_slope M htd
      (hcont.mono (Set.Icc_subset_Icc (le_of_lt hat) le_rfl))
      (hdiff.mono (Set.Ioo_subset_Ioo (le_of_lt hat) le_rfl))
  obtain ⟨ξ₁, hξ₁, hd₁⟩ := h1
  obtain ⟨ξ₂, hξ₂, hd₂⟩ := h2
  have hpos : 0 ≤ deriv M ξ₁ := by
    rw [hd₁]
    exact le_of_lt (div_pos (by linarith) (by linarith))
  have hneg : deriv M ξ₂ < 0 := by
    rw [hd₂]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hge := hsign ξ₁ ⟨hξ₁.1, lt_trans hξ₁.2 htd⟩ ξ₂ ⟨lt_trans hat hξ₂.1, hξ₂.2⟩
    (lt_trans hξ₁.2 hξ₂.1) hpos
  linarith

/-- Sharp constant `max(1, 2 * m_r^(1/r))` for `k = 1` in Theorem 1.1. -/
noncomputable def C_affine (r m_r : ℝ) : ℝ :=
  max 1 (2 * m_r ^ (1 / r))

/-- Sharp Carbery–Wright upper bound for `k = 1` (Section 4):
from `p^r * (N_r / u)^r ≤ max(1, 2^r * m_r)`, deduce `p ≤ max(1, 2 * m_r^(1/r)) * (u / N_r)`. -/
theorem affine_upper_bound {r u N_r p m_r : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hNr : 0 < N_r) (hp0 : 0 ≤ p) (hm : 0 ≤ m_r)
    (hM : p ^ r * (N_r / u) ^ r ≤ max 1 ((2 : ℝ) ^ r * m_r)) :
    p ≤ C_affine r m_r * (u / N_r) := by
  have hNr_pos : 0 < (N_r / u) ^ r := Real.rpow_pos_of_pos (div_pos hNr hu) r
  have hpr_le : p ^ r ≤ max 1 ((2 : ℝ) ^ r * m_r) * (u / N_r) ^ r := by
    have hinv : (u / N_r) ^ r = ((N_r / u) ^ r)⁻¹ := by
      rw [← Real.inv_rpow (le_of_lt (div_pos hNr hu))]
      congr 1
      field_simp
    rw [hinv]
    exact (le_mul_inv_iff₀ hNr_pos).mpr hM
  have hpow : (max 1 ((2 : ℝ) ^ r * m_r)) ^ (1 / r) = C_affine r m_r := by
    unfold C_affine
    have hmono : MonotoneOn (fun x : ℝ => x ^ (1 / r)) (Set.Ici 0) :=
      fun x hx y _ hxy => Real.rpow_le_rpow hx hxy (by positivity)
    rcases le_total 1 ((2 : ℝ) ^ r * m_r) with hle | hle
    · rw [max_eq_right hle,
          Real.mul_rpow (by positivity) hm,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show r * (1 / r) = 1 by field_simp, Real.rpow_one]
      have h1 : (1 : ℝ) ≤ 2 * m_r ^ (1 / r) := by
        have := hmono (show (0 : ℝ) ≤ 1 by norm_num) (mul_nonneg (by positivity) hm) hle
        dsimp only at this
        rw [Real.one_rpow, Real.mul_rpow (by positivity) hm,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show r * (1 / r) = 1 by field_simp, Real.rpow_one] at this
        exact this
      exact (max_eq_right h1).symm
    · rw [max_eq_left hle, Real.one_rpow]
      have h1 : 2 * m_r ^ (1 / r) ≤ 1 := by
        have := hmono (mul_nonneg (by positivity) hm) (show (0 : ℝ) ≤ 1 by norm_num) hle
        dsimp only at this
        rw [Real.one_rpow, Real.mul_rpow (by positivity) hm,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show r * (1 / r) = 1 by field_simp, Real.rpow_one] at this
        exact this
      exact (max_eq_left h1).symm
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hp0 r) hpr_le (by positivity : 0 ≤ 1 / r)
  rw [← Real.rpow_mul hp0, show r * (1 / r) = 1 by field_simp, Real.rpow_one,
      Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) (by positivity),
      hpow, ← Real.rpow_mul (by positivity), show r * (1 / r) = 1 by field_simp,
      Real.rpow_one] at hroot
  exact hroot

end R193
