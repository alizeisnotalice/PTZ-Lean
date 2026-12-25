import Mathlib

/-!
# R324: Orlicz Young Function and Luxemburg Norm

Formalizes the Orlicz Young function `Φ(u) = u * log(e + u)` and Luxemburg norm
properties used in Section 2 and Section 4 of R324 (*Dimension-Free Variation
and Jumps for Rough Singular Integrals*, Peng–Tang–Zheng).
-/

open MeasureTheory Set Filter Topology Real

namespace R324

/-- The Orlicz Young function `Φ(u) = u * log(e + u)` for `u : ℝ`. -/
noncomputable def Phi (u : ℝ) : ℝ := u * Real.log (Real.exp 1 + u)

@[simp]
lemma Phi_zero : Phi 0 = 0 := by
  simp [Phi]

lemma exp_one_add_pos {u : ℝ} (hu : 0 ≤ u) : 0 < Real.exp 1 + u := by
  have := Real.exp_pos 1
  linarith

lemma log_exp_one_add_ge_one {u : ℝ} (hu : 0 ≤ u) : 1 ≤ Real.log (Real.exp 1 + u) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + u) :=
      Real.log_le_log (Real.exp_pos 1) (by linarith)

lemma Phi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Phi u := by
  unfold Phi
  exact mul_nonneg hu (le_trans zero_le_one (log_exp_one_add_ge_one hu))

/-- Lower bound `u ≤ Φ(u)` for `u ≥ 0`, giving `‖K‖₁ ≤ ‖K‖_Φ`. -/
lemma le_Phi {u : ℝ} (hu : 0 ≤ u) : u ≤ Phi u := by
  unfold Phi
  calc u = u * 1 := (mul_one u).symm
    _ ≤ u * Real.log (Real.exp 1 + u) :=
      mul_le_mul_of_nonneg_left (log_exp_one_add_ge_one hu) hu

lemma Phi_monoOn : MonotoneOn Phi (Ici 0) := by
  intro x hx y hy hxy
  unfold Phi
  apply mul_le_mul hxy
  · exact Real.log_le_log (exp_one_add_pos hx) (by linarith)
  · exact le_trans zero_le_one (log_exp_one_add_ge_one hx)
  · exact hy

lemma Phi_le_Phi {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Phi x ≤ Phi y :=
  Phi_monoOn hx (le_trans hx hxy) hxy

/-- First derivative of `Φ` on `[0, ∞)`. -/
lemma hasDerivAt_Phi {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt Phi (Real.log (Real.exp 1 + u) + u / (Real.exp 1 + u)) u := by
  unfold Phi
  have hpos : Real.exp 1 + u ≠ 0 := ne_of_gt (exp_one_add_pos hu)
  have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have h2 : HasDerivAt (fun x : ℝ => Real.log (Real.exp 1 + x)) ((Real.exp 1 + u)⁻¹ * 1) u := by
    have hadd : HasDerivAt (fun x : ℝ => Real.exp 1 + x) 1 u :=
      (hasDerivAt_const u (Real.exp 1)).add (hasDerivAt_id u) |>.congr_deriv (by ring)
    exact hadd.log hpos |>.congr_deriv (by field_simp [hpos])
  convert h1.mul h2 using 1
  field_simp [hpos]

lemma continuousOn_Phi : ContinuousOn Phi (Ici 0) := by
  unfold Phi
  apply ContinuousOn.mul continuousOn_id
  apply ContinuousOn.log
  · exact continuousOn_const.add continuousOn_id
  · intro u hu; exact ne_of_gt (exp_one_add_pos hu)

/-- A globally continuous extension of `Φ` agreeing with `Φ` on `[0, ∞)`. -/
noncomputable def PhiAbs (u : ℝ) : ℝ := |u| * Real.log (Real.exp 1 + |u|)

lemma PhiAbs_eq_Phi {u : ℝ} (hu : 0 ≤ u) : PhiAbs u = Phi u := by
  simp [PhiAbs, Phi, abs_of_nonneg hu]

lemma continuous_PhiAbs : Continuous PhiAbs := by
  unfold PhiAbs
  apply Continuous.mul continuous_abs
  apply Continuous.log (continuous_const.add continuous_abs)
  intro u; exact ne_of_gt (exp_one_add_pos (abs_nonneg u))

/-- `Φ` is convex on `[0, ∞)`. -/
lemma convexOn_Phi : ConvexOn ℝ (Ici 0) Phi := by
  have hderiv_eq : EqOn (deriv Phi)
      (fun u => Real.log (Real.exp 1 + u) + u / (Real.exp 1 + u)) (interior (Ici 0)) := by
    intro u hu
    rw [interior_Ici] at hu
    exact (hasDerivAt_Phi (le_of_lt hu)).deriv
  have hderiv2 : ∀ u ∈ interior (Ici (0 : ℝ)),
      HasDerivAt (fun x => Real.log (Real.exp 1 + x) + x / (Real.exp 1 + x))
        ((2 * Real.exp 1 + u) / (Real.exp 1 + u) ^ 2) u := by
    intro u hu
    rw [interior_Ici] at hu
    have hu' : 0 ≤ u := le_of_lt hu
    have hpos : Real.exp 1 + u ≠ 0 := ne_of_gt (exp_one_add_pos hu')
    have hadd : HasDerivAt (fun x : ℝ => Real.exp 1 + x) 1 u :=
      ((hasDerivAt_const u (Real.exp 1)).add (hasDerivAt_id u)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun x : ℝ => Real.log (Real.exp 1 + x)) (1 / (Real.exp 1 + u)) u :=
      (hadd.log hpos).congr_deriv (by field_simp [hpos])
    have h2 : HasDerivAt (fun x : ℝ => x / (Real.exp 1 + x))
        (Real.exp 1 / (Real.exp 1 + u) ^ 2) u :=
      ((hasDerivAt_id u).div hadd hpos).congr_deriv (by field_simp [hpos])
    exact (h1.add h2).congr_deriv (by field_simp [hpos]; ring)
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) continuousOn_Phi ?_ ?_ ?_
  · intro u hu
    rw [interior_Ici] at hu
    exact (hasDerivAt_Phi (le_of_lt hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have heq : deriv Phi =ᶠ[𝓝 u]
        (fun x => Real.log (Real.exp 1 + x) + x / (Real.exp 1 + x)) := by
      filter_upwards [isOpen_interior.mem_nhds hu] with x hx
      exact hderiv_eq hx
    exact ((hderiv2 u hu).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro u hu
    have heq : deriv Phi =ᶠ[𝓝 u]
        (fun x => Real.log (Real.exp 1 + x) + x / (Real.exp 1 + x)) := by
      filter_upwards [isOpen_interior.mem_nhds hu] with x hx
      exact hderiv_eq hx
    have h2 := ((hderiv2 u hu).congr_of_eventuallyEq heq).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, h2]
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := hu
    exact div_nonneg (by have := Real.exp_pos 1; linarith) (sq_nonneg _)

/-- Key scaling inequality from Section 4: `Φ(z / B) ≤ Φ(z) / B` for `z ≥ 0` and `B ≥ 1`. -/
lemma Phi_div_le_div_Phi {z B : ℝ} (hz : 0 ≤ z) (hB : 1 ≤ B) :
    Phi (z / B) ≤ Phi z / B := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have h1 : 0 ≤ B⁻¹ := inv_nonneg.mpr (le_of_lt hBpos)
  have h2 : 0 ≤ 1 - B⁻¹ := by
    have : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
    linarith
  have hsum : B⁻¹ + (1 - B⁻¹) = 1 := by ring
  have hconv := convexOn_Phi.2 hz (le_refl (0 : ℝ)) h1 h2 hsum
  simp only [smul_eq_mul, mul_zero, add_zero, Phi_zero] at hconv
  have : B⁻¹ * z = z / B := by field_simp [ne_of_gt hBpos]
  rw [this] at hconv
  calc Phi (z / B) ≤ B⁻¹ * Phi z := hconv
    _ = Phi z / B := by field_simp [ne_of_gt hBpos]

/-- Midpoint convexity inequality for `Φ`. -/
lemma Phi_add_div_two_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Phi ((x + y) / 2) ≤ (Phi x + Phi y) / 2 := by
  have hconv := convexOn_Phi.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  convert hconv using 1 <;> ring

/-- Simple elementary bound used in equation (6): `max 1 B ≤ 1 + B` for `B ≥ 0`. -/
lemma max_one_le_one_add {B : ℝ} (hB : 0 ≤ B) : max 1 B ≤ 1 + B := by
  exact max_le (by linarith) (by linarith)

/-- The Luxemburg norm associated with `Φ(u) = u * log(e + u)` and measure `μ`. -/
noncomputable def luxemburgNorm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) : ℝ :=
  sInf {a : ℝ | 0 < a ∧ ∫ x, Phi (|g x| / a) ∂μ ≤ 1}

lemma luxemburgNorm_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) : 0 ≤ luxemburgNorm μ g := by
  apply Real.sInf_nonneg
  intro a ha
  exact le_of_lt ha.1

lemma luxemburgNorm_le_of_modular_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {a : ℝ}
    (ha : 0 < a) (hmod : ∫ x, Phi (|g x| / a) ∂μ ≤ 1) :
    luxemburgNorm μ g ≤ a := by
  apply csInf_le
  · refine ⟨0, fun b hb => le_of_lt hb.1⟩
  · exact ⟨ha, hmod⟩

/-- Per-frame Luxemburg norm bound from Section 4:
if `∫ Φ(|g| / (2a)) dμ ≤ B` with `a > 0` and `B ≥ 0`, then `‖g‖_{Φ,μ} ≤ 2a * max 1 B`. -/
lemma luxemburgNorm_le_two_mul_max {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {a B : ℝ}
    (ha : 0 < a) (_hB : 0 ≤ B)
    (hg : AEStronglyMeasurable g μ)
    (hint : Integrable (fun x => Phi (|g x| / (2 * a))) μ)
    (hmod : ∫ x, Phi (|g x| / (2 * a)) ∂μ ≤ B) :
    luxemburgNorm μ g ≤ 2 * a * max 1 B := by
  by_cases hle : B ≤ 1
  · rw [max_eq_left hle, mul_one]
    exact luxemburgNorm_le_of_modular_le_one (by positivity) (le_trans hmod hle)
  · push_neg at hle
    rw [max_eq_right (le_of_lt hle)]
    have hBpos : 0 < B := lt_trans zero_lt_one hle
    apply luxemburgNorm_le_of_modular_le_one (by positivity)
    have hpt : ∀ x, Phi (|g x| / (2 * a * B)) ≤ Phi (|g x| / (2 * a)) / B := by
      intro x
      have heq : |g x| / (2 * a * B) = (|g x| / (2 * a)) / B := by
        field_simp [ne_of_gt ha, ne_of_gt hBpos]
      rw [heq]
      exact Phi_div_le_div_Phi (div_nonneg (abs_nonneg _) (by positivity)) (le_of_lt hle)
    have hint_lhs : Integrable (fun x => Phi (|g x| / (2 * a * B))) μ := by
      have hm_arg : AEStronglyMeasurable (fun x => |g x| / (2 * a * B)) μ := by
        simpa [div_eq_mul_inv] using hg.norm.mul_const (2 * a * B)⁻¹
      have hm : AEStronglyMeasurable (fun x => Phi (|g x| / (2 * a * B))) μ := by
        have hcomp := continuous_PhiAbs.comp_aestronglyMeasurable hm_arg
        refine hcomp.congr (Eventually.of_forall fun x => ?_)
        exact PhiAbs_eq_Phi (div_nonneg (abs_nonneg _) (by positivity))
      exact (hint.div_const B).mono hm (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Phi_nonneg (div_nonneg (abs_nonneg _) (by positivity)))]
        have hpos_rhs : 0 ≤ Phi (|g x| / (2 * a)) / B :=
          div_nonneg (Phi_nonneg (div_nonneg (abs_nonneg _) (by positivity))) (le_of_lt hBpos)
        rw [Real.norm_of_nonneg hpos_rhs]
        exact hpt x)
    calc ∫ x, Phi (|g x| / (2 * a * B)) ∂μ
        ≤ ∫ x, Phi (|g x| / (2 * a)) / B ∂μ :=
          integral_mono hint_lhs (hint.div_const B) hpt
      _ = (∫ x, Phi (|g x| / (2 * a)) ∂μ) / B := integral_div B _
      _ ≤ B / B := div_le_div_of_nonneg_right hmod (le_of_lt hBpos)
      _ = 1 := div_self (ne_of_gt hBpos)

/-- Jensen's inequality for `Φ` on a probability measure. -/
lemma Phi_integral_le_integral_Phi {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f μ)
    (hΦf_int : Integrable (fun x => Phi (f x)) μ) :
    Phi (∫ x, f x ∂μ) ≤ ∫ x, Phi (f x) ∂μ :=
  convexOn_Phi.map_integral_le (continuousOn_Phi) isClosed_Ici
    (Eventually.of_forall hf_nonneg) hf_int hΦf_int

end R324
