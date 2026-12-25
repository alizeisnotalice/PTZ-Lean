import Mathlib
import R210.Basic

/-!
# R210 Section 4: Polygonal Boundary Layer & Arc Curvature Overlap

Formalizes:
1. Inscribed regular `N`-gon apothem bound: for `N ≥ 3`, `δ = 1 / N`, `a = cos (π / N)`,
   `a ≥ 1 - π² * δ² / 2` and `a > 1 - 9 * δ²` (since `π² / 2 < 9`).
2. Rescaled annulus algebraic identity (eq. 4.2):
   for `ξ = a * n + δ * u * t + δ² * v * n` with `n, t` orthonormal,
   `(|ξ| - 1) / δ² = ((a² - 1) / δ² + 2 * a * v + δ² * v² + u²) / (|ξ| + 1)`.
3. Arc curvature overlap bound:
   for `φ(x) = √(1 - x²)` on `(-1, 1)`, `φ''(x) = -(1 - x²)^{-3/2} ≤ -1`,
   hence `d/dv (φ(s + v) + φ(s - v)) ≤ -2 * v` for `v ≥ 0`,
   hence if `|φ(s + v) + φ(s - v) - ζ₂| ≤ C * δ²` and `|φ(s + v') + φ(s - v') - ζ₂| ≤ C * δ²`
   for `v, v' ≥ 0`, then `|v - v'|² ≤ |v² - v'²| ≤ 2 * C * δ²` and `|v - v'| ≤ √(2 * C) * δ`.
-/

noncomputable section

namespace R210

/-- Inscribed regular `N`-gon apothem lower bound:
`cos (π * δ) ≥ 1 - π² * δ² / 2` for all `δ : ℝ` (via `cos x ≥ 1 - x² / 2`). -/
theorem apothem_ge_one_sub_pi_sq_div_two (δ : ℝ) :
    1 - Real.pi ^ 2 * δ ^ 2 / 2 ≤ Real.cos (Real.pi * δ) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi * δ)
  have hsq : (Real.pi * δ) ^ 2 = Real.pi ^ 2 * δ ^ 2 := by ring
  linarith

/-- Inscribed regular `N`-gon apothem bound used in Section 4:
for `N ≥ 3`, `δ = 1 / N`, `a = cos (π / N)` satisfies `a > 1 - 9 * δ²`
(since `π² / 2 < 9` and `δ² > 0`). -/
theorem apothem_gt_one_sub_nine_sq {N : ℕ} (hN : 3 ≤ N) :
    1 - 9 * (1 / (N : ℝ)) ^ 2 < Real.cos (Real.pi / (N : ℝ)) := by
  have hδ_pos : 0 < (1 / (N : ℝ)) := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_sq_lt : Real.pi ^ 2 / 2 < 9 := by nlinarith
  have h1 : 1 - Real.pi ^ 2 * (1 / (N : ℝ)) ^ 2 / 2 ≤ Real.cos (Real.pi * (1 / (N : ℝ))) :=
    apothem_ge_one_sub_pi_sq_div_two (1 / (N : ℝ))
  have heq : Real.pi * (1 / (N : ℝ)) = Real.pi / (N : ℝ) := by ring
  rw [heq] at h1
  have hδ_sq_pos : 0 < (1 / (N : ℝ)) ^ 2 := sq_pos_of_pos hδ_pos
  nlinarith

/-- Squared Euclidean norm of `ξ = a * n + δ * u * t + δ² * v * n` for orthonormal `(n, t)`. -/
theorem rescaled_norm_sq {a δ u v : ℝ} {n t : ℝ × ℝ}
    (hn : dot n n = 1) (ht : dot t t = 1) (hnt : dot n t = 0) :
    let ξ : ℝ × ℝ := ((a + δ ^ 2 * v) * n.1 + δ * u * t.1,
                      (a + δ ^ 2 * v) * n.2 + δ * u * t.2)
    dot ξ ξ = a ^ 2 + δ ^ 2 * (2 * a * v + δ ^ 2 * v ^ 2 + u ^ 2) := by
  intro ξ
  have hexpand : dot ξ ξ =
      (a + δ ^ 2 * v) ^ 2 * dot n n +
      2 * (a + δ ^ 2 * v) * (δ * u) * dot n t +
      (δ * u) ^ 2 * dot t t := by
    simp [dot, ξ]; ring
  rw [hexpand, hn, ht, hnt]
  ring

/-- Rescaled annulus algebraic identity (Section 4, eq. 4.2):
for `ξ = a * n + δ * u * t + δ² * v * n` with `n, t` orthonormal and `δ ≠ 0`,
`(‖ξ‖ - 1) / δ² = ((a² - 1) / δ² + 2 * a * v + δ² * v² + u²) / (‖ξ‖ + 1)`. -/
theorem rescaled_annulus_identity {a δ u v : ℝ} {n t : ℝ × ℝ}
    (hδ : δ ≠ 0) (hn : dot n n = 1) (ht : dot t t = 1) (hnt : dot n t = 0) :
    let ξ : ℝ × ℝ := ((a + δ ^ 2 * v) * n.1 + δ * u * t.1,
                      (a + δ ^ 2 * v) * n.2 + δ * u * t.2)
    let r := Real.sqrt (dot ξ ξ)
    (r - 1) / δ ^ 2 = ((a ^ 2 - 1) / δ ^ 2 + 2 * a * v + δ ^ 2 * v ^ 2 + u ^ 2) / (r + 1) := by
  intro ξ r
  have hnorm_sq : dot ξ ξ = a ^ 2 + δ ^ 2 * (2 * a * v + δ ^ 2 * v ^ 2 + u ^ 2) :=
    rescaled_norm_sq hn ht hnt
  have hdot_nn : 0 ≤ dot ξ ξ := by
    simp [dot]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = dot ξ ξ := Real.sq_sqrt hdot_nn
  have hr1_ne : r + 1 ≠ 0 := by linarith
  have hδ2_ne : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  field_simp [hr1_ne, hδ2_ne]
  calc (r - 1) * (δ ^ 2 * (r + 1))
      = δ ^ 2 * (r ^ 2 - 1) := by ring
    _ = δ ^ 2 * (a ^ 2 + δ ^ 2 * (2 * a * v + δ ^ 2 * v ^ 2 + u ^ 2) - 1) := by
        rw [hr_sq, hnorm_sq]
    _ = (a ^ 2 - 1 + 2 * a * v * δ ^ 2 + δ ^ 2 * v ^ 2 * δ ^ 2 + u ^ 2 * δ ^ 2) * δ ^ 2 := by
        ring

/-- Upper semicircle graph `φ(x) = √(1 - x²)`. -/
def upperArc (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

/-- First derivative of `upperArc`: `φ'(x) = -x / √(1 - x²)` for `|x| < 1`. -/
lemma hasDerivAt_upperArc {x : ℝ} (hx : x ^ 2 < 1) :
    HasDerivAt upperArc (-x / Real.sqrt (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by linarith
  have hinner : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
    have := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    convert this using 1
    ring
  have hcomp := hinner.sqrt hpos.ne'
  convert hcomp using 1
  field_simp [Real.sqrt_ne_zero'.mpr hpos]
  ring

/-- Second derivative of `upperArc`: `φ''(x) = -(1 - x²)^{-3/2}` for `|x| < 1`. -/
lemma hasDerivAt_upperArc_deriv {x : ℝ} (hx : x ^ 2 < 1) :
    HasDerivAt (fun y : ℝ => -y / Real.sqrt (1 - y ^ 2))
      (-(1 / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2)))) x := by
  have hpos : 0 < 1 - x ^ 2 := by linarith
  have hsqrt_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hnum : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
  have hden : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x :=
    hasDerivAt_upperArc hx
  have hquot := hnum.div hden hsqrt_ne
  convert hquot using 1
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hsqrt_ne]
  nlinarith [hsq]

/-- Curvature bound: `φ''(x) ≤ -1` for all `x` with `x² < 1`. -/
theorem upperArc_second_deriv_le_neg_one {x : ℝ} (hx : x ^ 2 < 1) :
    -(1 / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))) ≤ -1 := by
  have hpos : 0 < 1 - x ^ 2 := by linarith
  have hle1 : 1 - x ^ 2 ≤ 1 := by linarith [sq_nonneg x]
  have hsqrt_le1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle1
      _ = 1 := Real.sqrt_one
  have hprod_le1 : (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) ≤ 1 := by
    nlinarith [Real.sqrt_nonneg (1 - x ^ 2)]
  have hprod_pos : 0 < (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) :=
    mul_pos hpos (Real.sqrt_pos.mpr hpos)
  have hinv : 1 ≤ 1 / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) := by
    rw [le_div_iff₀ hprod_pos]; linarith
  linarith

/-- For `g(v) = φ(s + v) + φ(s - v)`, its derivative satisfies `g'(v) ≤ -2 * v`
whenever `s + v, s - v ∈ (-1, 1)` and `v ≥ 0`. -/
theorem arc_sum_deriv_le_neg_two_mul {s v : ℝ} (hv : 0 ≤ v)
    (hplus : (s + v) ^ 2 < 1) (hminus : (s - v) ^ 2 < 1) :
    deriv (fun t => upperArc (s + t) + upperArc (s - t)) v ≤ -2 * v := by
  have hd1 : HasDerivAt (fun t => upperArc (s + t))
      (-(s + v) / Real.sqrt (1 - (s + v) ^ 2)) v := by
    have h := (hasDerivAt_upperArc hplus).comp v ((hasDerivAt_const v s).add (hasDerivAt_id v))
    convert h using 1; ring
  have hd2 : HasDerivAt (fun t => upperArc (s - t))
      ((s - v) / Real.sqrt (1 - (s - v) ^ 2)) v := by
    have h := (hasDerivAt_upperArc hminus).comp v ((hasDerivAt_const v s).sub (hasDerivAt_id v))
    convert h using 1; ring
  have hd : HasDerivAt (fun t => upperArc (s + t) + upperArc (s - t))
      (-(s + v) / Real.sqrt (1 - (s + v) ^ 2) - (-(s - v) / Real.sqrt (1 - (s - v) ^ 2))) v := by
    convert hd1.add hd2 using 1; ring
  rw [hd.deriv]
  -- Apply MVT to φ' on [s - v, s + v]: φ'(s+v) - φ'(s-v) = φ''(c) * (2v) ≤ -2v
  set f' := fun y : ℝ => -y / Real.sqrt (1 - y ^ 2)
  have hle : s - v ≤ s + v := by linarith
  by_cases heq : v = 0
  · subst heq; simp
  · have hlt : s - v < s + v := by
      have : 0 < v := lt_of_le_of_ne hv (Ne.symm heq)
      linarith
    have hcont : ContinuousOn f' (Set.Icc (s - v) (s + v)) := by
      intro x hx
      have hx2 : x ^ 2 < 1 := by
        rcases le_total x 0 with hxn | hxp
        · nlinarith [hx.1, hx.2, hminus]
        · nlinarith [hx.1, hx.2, hplus]
      exact (hasDerivAt_upperArc_deriv hx2).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f' (Set.Ioo (s - v) (s + v)) := by
      intro x hx
      have hx2 : x ^ 2 < 1 := by
        rcases le_total x 0 with hxn | hxp
        · nlinarith [hx.1, hx.2, hminus]
        · nlinarith [hx.1, hx.2, hplus]
      exact (hasDerivAt_upperArc_deriv hx2).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f' hlt hcont hdiff
    have hc2 : c ^ 2 < 1 := by
      rcases le_total c 0 with hcn | hcp
      · nlinarith [hc.1, hc.2, hminus]
      · nlinarith [hc.1, hc.2, hplus]
    have hfc : deriv f' c ≤ -1 := by
      rw [(hasDerivAt_upperArc_deriv hc2).deriv]
      exact upperArc_second_deriv_le_neg_one hc2
    have hslope : (f' (s + v) - f' (s - v)) / (2 * v) ≤ -1 := by
      have hden : s + v - (s - v) = 2 * v := by ring
      rw [hden] at hmv
      linarith
    have h2v_pos : 0 < 2 * v := by
      have : 0 < v := lt_of_le_of_ne hv (Ne.symm heq)
      linarith
    have := (div_le_iff₀ h2v_pos).mp hslope
    linarith

/-- Elementary inequality for nonnegative reals: `|v - v'|² ≤ |v² - v'²|`. -/
lemma sq_abs_sub_le_abs_sq_sub {v v' : ℝ} (hv : 0 ≤ v) (hv' : 0 ≤ v') :
    |v - v'| ^ 2 ≤ |v ^ 2 - v' ^ 2| := by
  have hsum : |v - v'| ≤ v + v' := by
    rw [abs_le]; constructor <;> linarith
  have hfac : |v ^ 2 - v' ^ 2| = |v - v'| * (v + v') := by
    have hnn : 0 ≤ v + v' := by linarith
    have heq : v ^ 2 - v' ^ 2 = (v - v') * (v + v') := by ring
    rw [heq, abs_mul, abs_of_nonneg hnn]
  rw [hfac, sq]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

private lemma sq_lt_one_of_between {l x r : ℝ} (hl : l ^ 2 < 1) (hr : r ^ 2 < 1)
    (h1 : l ≤ x) (h2 : x ≤ r) : x ^ 2 < 1 := by
  rcases le_total x 0 with hn | hp
  · nlinarith [hl, h1, hn]
  · nlinarith [hr, h2, hp]

/-- Arc curvature overlap bound (Section 4):
if `g(v) = φ(s + v) + φ(s - v)` satisfies `g(v), g(v')` within `C * δ²` of `ζ₂`
for `0 ≤ v, v'` with `(s ± v)² < 1` and `(s ± v')² < 1`, then
`|v - v'|² ≤ |v² - v'²| ≤ 2 * C * δ²` and hence `|v - v'| ≤ √(2 * C) * δ`. -/
theorem arc_curvature_overlap {s v v' ζ₂ C δ : ℝ}
    (hv : 0 ≤ v) (hv' : 0 ≤ v') (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hplus : (s + v) ^ 2 < 1) (hminus : (s - v) ^ 2 < 1)
    (hplus' : (s + v') ^ 2 < 1) (hminus' : (s - v') ^ 2 < 1)
    (h1 : |upperArc (s + v) + upperArc (s - v) - ζ₂| ≤ C * δ ^ 2)
    (h2 : |upperArc (s + v') + upperArc (s - v') - ζ₂| ≤ C * δ ^ 2) :
    |v - v'| ≤ Real.sqrt (2 * C) * δ := by
  set g := fun t : ℝ => upperArc (s + t) + upperArc (s - t)
  have hg_diff : |g v - g v'| ≤ 2 * C * δ ^ 2 := by
    have htri : |g v - g v'| ≤ |g v - ζ₂| + |g v' - ζ₂| := by
      calc |g v - g v'| = |(g v - ζ₂) - (g v' - ζ₂)| := by ring_nf
        _ ≤ |g v - ζ₂| + |g v' - ζ₂| := abs_sub _ _
    linarith
  -- Show |v² - v'²| ≤ |g v - g v'| by applying MVT to h(t) = g(t) + t²
  have hsq_diff : |v ^ 2 - v' ^ 2| ≤ |g v - g v'| := by
    -- Helper: if 0 ≤ a ≤ b and (s ± a)², (s ± b)² < 1, then g(b) + b² ≤ g(a) + a²
    have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        (s + a) ^ 2 < 1 → (s - a) ^ 2 < 1 → (s + b) ^ 2 < 1 → (s - b) ^ 2 < 1 →
        b ^ 2 - a ^ 2 ≤ g a - g b := by
      intro a b ha hab _ _ hpb hmb
      by_cases heq : a = b
      · subst heq; simp
      · have hlt : a < b := lt_of_le_of_ne hab heq
        set h := fun t : ℝ => g t + t ^ 2
        have hderiv_at : ∀ t ∈ Set.Icc a b,
            HasDerivAt h (deriv g t + 2 * t) t := by
          intro t ht
          have hpt : (s + t) ^ 2 < 1 :=
            sq_lt_one_of_between hmb hpb (by linarith [ha, ht.1, ht.2]) (by linarith [ht.2])
          have hmt : (s - t) ^ 2 < 1 :=
            sq_lt_one_of_between hmb hpb (by linarith [ht.2]) (by linarith [ha, ht.1, ht.2])
          have hg_hd : DifferentiableAt ℝ g t := by
            have hd1 := (hasDerivAt_upperArc hpt).comp t
              ((hasDerivAt_const t s).add (hasDerivAt_id t))
            have hd2 := (hasDerivAt_upperArc hmt).comp t
              ((hasDerivAt_const t s).sub (hasDerivAt_id t))
            exact (hd1.add hd2).differentiableAt
          have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
            convert hasDerivAt_pow 2 t using 1; ring
          exact hg_hd.hasDerivAt.add ht2
        have hcont : ContinuousOn h (Set.Icc a b) :=
          fun t ht => (hderiv_at t ht).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ h (Set.Ioo a b) :=
          fun t ht => (hderiv_at t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope h hlt hcont hdiff
        have hc_icc := Set.Ioo_subset_Icc_self hc
        have hc_nn : 0 ≤ c := le_trans ha hc_icc.1
        have hpc : (s + c) ^ 2 < 1 :=
          sq_lt_one_of_between hmb hpb (by linarith [ha, hc_icc.1, hc_icc.2]) (by linarith [hc_icc.2])
        have hmc : (s - c) ^ 2 < 1 :=
          sq_lt_one_of_between hmb hpb (by linarith [hc_icc.2]) (by linarith [ha, hc_icc.1, hc_icc.2])
        have hhc : deriv h c ≤ 0 := by
          rw [(hderiv_at c hc_icc).deriv]
          have := arc_sum_deriv_le_neg_two_mul hc_nn hpc hmc
          linarith
        have hslope_le : (h b - h a) / (b - a) ≤ 0 := by linarith
        have hba_pos : 0 < b - a := by linarith
        have hle0 : h b - h a ≤ 0 := (div_le_iff₀ hba_pos).mp hslope_le |>.trans_eq (by ring)
        dsimp [h] at hle0
        linarith
    rcases le_total v v' with hle | hge
    · have h := hmono v v' hv hle hplus hminus hplus' hminus'
      have hnonneg : 0 ≤ v' ^ 2 - v ^ 2 := by nlinarith
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
      exact h.trans (le_abs_self _)
    · have h := hmono v' v hv' hge hplus' hminus' hplus hminus
      have hnonneg : 0 ≤ v ^ 2 - v' ^ 2 := by nlinarith
      rw [abs_of_nonneg hnonneg]
      exact h.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  have hsq : |v - v'| ^ 2 ≤ 2 * C * δ ^ 2 :=
    (sq_abs_sub_le_abs_sq_sub hv hv').trans (hsq_diff.trans hg_diff)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hδ] at hsqrt
  exact hsqrt

end R210
