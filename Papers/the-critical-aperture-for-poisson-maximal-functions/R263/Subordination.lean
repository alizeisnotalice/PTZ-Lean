import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# R263: Subordination Kernel Properties

Formalizes the Poisson–heat subordination kernel from Section 2 of
*The Critical Aperture for Poisson Maximal Functions* (Peng, Tang, Zheng):
`k_t(s) = t / (2 √π) · s^{-3/2} · exp(-t² / (4s))`.

Main results:
* `k_pos`, `k_nonneg`: strict positivity and nonnegativity for `t > 0, s > 0`.
* `hasDerivAt_k`: exact derivative `s · k_t'(s) = k_t(s) · (-3/2 + t² / (4s))`.
* `integral_k`: normalization `∫_{s > 0} k_t(s) ds = 1`.
* `integral_k_mul_inv`: moment `∫_{s > 0} k_t(s) · (t² / (4s)) ds = 1 / 2`.
* `integral_s_abs_deriv_k_le`: vertical derivative bound `∫_{s > 0} s |k_t'(s)| ds ≤ 2`.
-/

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace R263

/-- The subordination kernel `k_t(s) = t / (2 √π) · s^{-3/2} · exp(-t² / (4s))`. -/
def k (t s : ℝ) : ℝ :=
  t / (2 * √π) * s ^ (-(3 / 2 : ℝ)) * exp (-(t ^ 2 / (4 * s)))

/-- For `s > 0`, `s ^ (-(3/2 : ℝ)) = (s * √s)⁻¹`. -/
lemma rpow_neg_three_halves_eq {s : ℝ} (hs : 0 < s) :
    s ^ (-(3 / 2 : ℝ)) = (s * √s)⁻¹ := by
  have h1 : s ^ (3 / 2 : ℝ) = s * √s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hs, rpow_one, ← sqrt_eq_rpow]
  rw [rpow_neg hs.le, h1]

lemma k_eq_inv_mul_sqrt {t s : ℝ} (hs : 0 < s) :
    k t s = t / (2 * √π) * (s * √s)⁻¹ * exp (-(t ^ 2 / (4 * s))) := by
  simp only [k, rpow_neg_three_halves_eq hs]

lemma k_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : 0 < k t s := by
  unfold k
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hrp : 0 < s ^ (-(3 / 2 : ℝ)) := rpow_pos_of_pos hs _
  positivity

lemma k_nonneg {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) : 0 ≤ k t s := by
  unfold k
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hrp : 0 < s ^ (-(3 / 2 : ℝ)) := rpow_pos_of_pos hs _
  positivity

/-- Exact derivative of `k t` at any `s > 0`:
`k_t'(s) = k_t(s) · (-3 / (2s) + t² / (4s²))`. -/
lemma hasDerivAt_k (t : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (k t) (k t s * (-3 / (2 * s) + t ^ 2 / (4 * s ^ 2))) s := by
  have h_rpow : HasDerivAt (fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ) - 1)) s :=
    hasDerivAt_rpow_const (Or.inl hs.ne')
  have h_arg : HasDerivAt (fun x : ℝ => -(t ^ 2 / (4 * x))) (t ^ 2 / (4 * s ^ 2)) s := by
    have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs.ne'
    have hmul := hinv.const_mul (-(t ^ 2 / 4))
    convert hmul using 1
    · ext x; ring
    · field_simp
  have h_exp : HasDerivAt (fun x : ℝ => exp (-(t ^ 2 / (4 * x))))
      (exp (-(t ^ 2 / (4 * s))) * (t ^ 2 / (4 * s ^ 2))) s :=
    h_arg.exp
  have h_prod := (h_rpow.const_mul (t / (2 * √π))).mul h_exp
  convert h_prod using 1
  · have h_step : s ^ (-(3 / 2 : ℝ) - 1) = s ^ (-(3 / 2 : ℝ)) * s⁻¹ := by
      rw [rpow_sub hs, rpow_one, div_eq_mul_inv]
    rw [h_step]
    unfold k
    field_simp
    ring

lemma deriv_k (t : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (k t) s = k t s * (-3 / (2 * s) + t ^ 2 / (4 * s ^ 2)) :=
  (hasDerivAt_k t hs).deriv

lemma mul_deriv_k (t : ℝ) {s : ℝ} (hs : 0 < s) :
    s * deriv (k t) s = k t s * (-3 / 2 + t ^ 2 / (4 * s)) := by
  rw [deriv_k t hs]
  field_simp
  ring

/-! ### Gaussian substitution helpers -/

/-- For `t > 0`, we work directly with `integral_gaussian_Ioi`
and the change of variables `v = t / (2√s)`. -/
private lemma hasDerivAt_phi {t s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ => t / (2 * √x)) (-(t / (4 * s * √s))) s := by
  have hsqrt : HasDerivAt sqrt (1 / (2 * √s)) s := hasDerivAt_sqrt hs.ne'
  have hmul : HasDerivAt (fun x => 2 * √x) (1 / √s) s := by
    convert hsqrt.const_mul 2 using 1
    field_simp
  have hinv := hmul.inv (by positivity : 2 * √s ≠ 0)
  have hres := hinv.const_mul t
  convert hres using 1
  have hsq : √s ^ 2 = s := sq_sqrt hs.le
  have hsr : √s ≠ 0 := (sqrt_pos.mpr hs).ne'
  have hs0 : s ≠ 0 := hs.ne'
  field_simp
  left
  rw [mul_pow, hsq]
  ring

private lemma image_phi_Ioi {t : ℝ} (ht : 0 < t) :
    (fun s : ℝ => t / (2 * √s)) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [mem_Ioi] at hs ⊢
    positivity
  · intro hv
    simp only [mem_Ioi] at hv
    refine ⟨t ^ 2 / (4 * v ^ 2), show 0 < t ^ 2 / (4 * v ^ 2) by positivity, ?_⟩
    dsimp only
    have hsqrt : √(t ^ 2 / (4 * v ^ 2)) = t / (2 * v) := by
      rw [sqrt_div (sq_nonneg t), sqrt_sq ht.le,
          show (4 * v ^ 2 : ℝ) = (2 * v) ^ 2 by ring, sqrt_sq (by linarith : 0 ≤ 2 * v)]
    rw [hsqrt]
    field_simp
    ring

private lemma injOn_phi_Ioi {t : ℝ} (ht : 0 < t) :
    InjOn (fun s : ℝ => t / (2 * √s)) (Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have h1 : b = a := by
    have ha' : 2 * √a ≠ 0 := by positivity
    have hb' : 2 * √b ≠ 0 := by positivity
    have ht' : t ≠ 0 := ht.ne'
    field_simp at hab
    exact hab.resolve_right ht'
  exact h1.symm

/-- Normalization of the subordination kernel: `∫_{s > 0} k_t(s) ds = 1`. -/
theorem integral_k {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), k t s = 1 := by
  let φ : ℝ → ℝ := fun s => t / (2 * √s)
  let φ' : ℝ → ℝ := fun s => -(t / (4 * s * √s))
  let g : ℝ → ℝ := fun v => (2 / √π) * exp (-v ^ 2)
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ioi (0 : ℝ)) s :=
    fun s hs => (hasDerivAt_phi hs).hasDerivWithinAt
  have h_sub := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv (injOn_phi_Ioi ht) g
  rw [image_phi_Ioi ht] at h_sub
  have h_eq : ∫ s in Ioi (0 : ℝ), |φ' s| • g (φ s) = ∫ s in Ioi (0 : ℝ), k t s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [mem_Ioi] at hs
    simp only [smul_eq_mul, φ', φ, g]
    have hpos : 0 < t / (4 * s * √s) := by positivity
    rw [abs_neg, abs_of_pos hpos, k_eq_inv_mul_sqrt hs]
    have harg : -((t / (2 * √s)) ^ 2) = -(t ^ 2 / (4 * s)) := by
      congr 1
      rw [div_pow, mul_pow, sq_sqrt hs.le]
      norm_num
    rw [harg]
    field_simp
    ring
  rw [← h_eq, ← h_sub]
  simp only [g]
  rw [integral_const_mul]
  have hG : ∫ a in Ioi (0 : ℝ), exp (-a ^ 2) = √π / 2 := by
    have := integral_gaussian_Ioi (1 : ℝ)
    simpa [div_one] using this
  rw [hG]
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  field_simp

/-- Integrability of `k_t` on `(0, ∞)`. -/
lemma integrableOn_k {t : ℝ} (ht : 0 < t) :
    IntegrableOn (k t) (Ioi (0 : ℝ)) := by
  by_contra h
  have := integral_undef h
  have h1 := integral_k ht
  linarith

/-- Second Gaussian half-line integral: `∫_{v > 0} v² exp(-v²) dv = √π / 4`. -/
lemma integral_sq_mul_gaussian_Ioi :
    ∫ v in Ioi (0 : ℝ), v ^ 2 * exp (-v ^ 2) = √π / 4 := by
  have h_ibp : ∫ v in Ioi (0 : ℝ), v ^ 2 * exp (-v ^ 2) =
      (1 / 2) * ∫ v in Ioi (0 : ℝ), exp (-v ^ 2) := by
    have h_u : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => x) 1 v :=
      fun v _ => hasDerivAt_id v
    have h_v : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * exp (-x ^ 2))
        (v * exp (-v ^ 2)) v := by
      intro v _
      have h1 : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * v)) v := by
        simpa [pow_one] using (hasDerivAt_pow 2 v).neg
      convert h1.exp.const_mul (-(1 / 2 : ℝ)) using 1
      ring
    have h_int_half : IntegrableOn (fun v : ℝ => exp (-(1 / 2 : ℝ) * v ^ 2)) (Ioi (0 : ℝ)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
    have h_int_one : IntegrableOn (fun v : ℝ => exp (-v ^ 2)) (Ioi (0 : ℝ)) := by
      simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
    have h_int_uv' : IntegrableOn (fun v : ℝ => v * (v * exp (-v ^ 2))) (Ioi (0 : ℝ)) := by
      have : ∀ v ∈ Ioi (0 : ℝ), ‖v * (v * exp (-v ^ 2))‖ ≤ 2 * exp (-(1 / 2 : ℝ) * v ^ 2) := by
        intro v hv
        simp only [mem_Ioi] at hv
        rw [Real.norm_of_nonneg (by positivity)]
        have hv_le : v ^ 2 / 2 ≤ exp (v ^ 2 / 2) := by linarith [add_one_le_exp (v ^ 2 / 2)]
        have h1 : v ^ 2 ≤ 2 * exp (v ^ 2 / 2) := by linarith
        calc v * (v * exp (-v ^ 2)) = v ^ 2 * exp (-v ^ 2) := by ring
          _ ≤ (2 * exp (v ^ 2 / 2)) * exp (-v ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (exp_nonneg _)
          _ = 2 * (exp (v ^ 2 / 2) * exp (-v ^ 2)) := by ring
          _ = 2 * exp (-(1 / 2 : ℝ) * v ^ 2) := by rw [← exp_add]; congr 2; ring
      exact (h_int_half.const_mul 2).mono' (by fun_prop)
        (ae_restrict_of_forall_mem measurableSet_Ioi this)
    have h_int_u'v : IntegrableOn (fun v : ℝ => 1 * (-(1 / 2 : ℝ) * exp (-v ^ 2))) (Ioi (0 : ℝ)) := by
      simpa [one_mul] using h_int_one.const_mul (-(1 / 2 : ℝ))
    have h_zero : Tendsto (fun v : ℝ => v * (-(1 / 2 : ℝ) * exp (-v ^ 2))) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun v : ℝ => v * (-(1 / 2 : ℝ) * exp (-v ^ 2))) := by fun_prop
      have h := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h
    have h_top : Tendsto (fun v : ℝ => v * (-(1 / 2 : ℝ) * exp (-v ^ 2))) atTop (𝓝 0) := by
      have h_ev : ∀ᶠ v : ℝ in atTop,
          ‖v * (-(1 / 2 : ℝ) * exp (-v ^ 2))‖ ≤ (1 / 2 : ℝ) * (v * exp (-v)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ v),
            abs_mul, abs_of_nonpos (by norm_num : (-(1 / 2 : ℝ)) ≤ 0),
            abs_of_pos (exp_pos _)]
        have : -v ^ 2 ≤ -v := by nlinarith
        have hexp := exp_le_exp.mpr this
        nlinarith
      have h_lim : Tendsto (fun v : ℝ => (1 / 2 : ℝ) * (v * exp (-v))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun v : ℝ => v ^ 1 * exp (-v)) atTop (𝓝 0) :=
          tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        simpa using h1.const_mul (1 / 2 : ℝ)
      exact squeeze_zero_norm' h_ev h_lim
    have h_part := integral_Ioi_mul_deriv_eq_deriv_mul
      h_u h_v h_int_uv' h_int_u'v h_zero h_top
    simp only [sub_self, zero_sub] at h_part
    calc ∫ v in Ioi (0 : ℝ), v ^ 2 * exp (-v ^ 2)
        = ∫ v in Ioi (0 : ℝ), v * (v * exp (-v ^ 2)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun v _ => by ring
      _ = -(∫ v in Ioi (0 : ℝ), 1 * (-(1 / 2 : ℝ) * exp (-v ^ 2))) := h_part
      _ = ∫ v in Ioi (0 : ℝ), (1 / 2 : ℝ) * exp (-v ^ 2) := by
          rw [← integral_neg]
          refine setIntegral_congr_fun measurableSet_Ioi fun v _ => by ring
      _ = (1 / 2 : ℝ) * ∫ v in Ioi (0 : ℝ), exp (-v ^ 2) := integral_const_mul _ _
  rw [h_ibp]
  have hG : ∫ a in Ioi (0 : ℝ), exp (-a ^ 2) = √π / 2 := by
    have := integral_gaussian_Ioi (1 : ℝ)
    simpa [div_one] using this
  rw [hG]
  ring

/-- Moment identity: `∫_{s > 0} k_t(s) · (t² / (4s)) ds = 1 / 2`. -/
theorem integral_k_mul_inv {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), k t s * (t ^ 2 / (4 * s)) = 1 / 2 := by
  let φ : ℝ → ℝ := fun s => t / (2 * √s)
  let φ' : ℝ → ℝ := fun s => -(t / (4 * s * √s))
  let g : ℝ → ℝ := fun v => (2 / √π) * (v ^ 2 * exp (-v ^ 2))
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ioi (0 : ℝ)) s :=
    fun s hs => (hasDerivAt_phi hs).hasDerivWithinAt
  have h_sub := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv (injOn_phi_Ioi ht) g
  rw [image_phi_Ioi ht] at h_sub
  have h_eq : ∫ s in Ioi (0 : ℝ), |φ' s| • g (φ s) =
      ∫ s in Ioi (0 : ℝ), k t s * (t ^ 2 / (4 * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [mem_Ioi] at hs
    simp only [smul_eq_mul, φ', φ, g]
    have hpos : 0 < t / (4 * s * √s) := by positivity
    rw [abs_neg, abs_of_pos hpos, k_eq_inv_mul_sqrt hs]
    have hsq_arg : (t / (2 * √s)) ^ 2 = t ^ 2 / (4 * s) := by
      rw [div_pow, mul_pow, sq_sqrt hs.le]
      norm_num
    rw [hsq_arg]
    field_simp
    ring
  rw [← h_eq, ← h_sub]
  simp only [g]
  rw [integral_const_mul, integral_sq_mul_gaussian_Ioi]
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  field_simp
  norm_num

lemma integrableOn_k_mul_inv {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => k t s * (t ^ 2 / (4 * s))) (Ioi (0 : ℝ)) := by
  by_contra h
  have := integral_undef h
  have h1 := integral_k_mul_inv ht
  norm_num at h1
  linarith

/-- Vertical derivative bound (Section 2.2 of R263):
`∫_{s > 0} s |k_t'(s)| ds ≤ 3/2 + 1/2 = 2`. -/
theorem integral_s_abs_deriv_k_le {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), s * |deriv (k t) s| ≤ 2 := by
  have h_dom : ∀ s ∈ Ioi (0 : ℝ),
      s * |deriv (k t) s| ≤ (3 / 2 : ℝ) * k t s + k t s * (t ^ 2 / (4 * s)) := by
    intro s hs
    simp only [mem_Ioi] at hs
    have hk_pos : 0 < k t s := k_pos ht hs
    have h_eq : s * |deriv (k t) s| = |s * deriv (k t) s| := by
      rw [abs_mul, abs_of_pos hs]
    rw [h_eq, mul_deriv_k t hs, abs_mul, abs_of_pos hk_pos]
    have h_tri : |(-3 / 2 + t ^ 2 / (4 * s))| ≤ 3 / 2 + t ^ 2 / (4 * s) := by
      calc |(-3 / 2 + t ^ 2 / (4 * s))|
          ≤ |-3 / 2| + |t ^ 2 / (4 * s)| := abs_add_le _ _
        _ = 3 / 2 + t ^ 2 / (4 * s) := by
            rw [abs_of_neg (by norm_num : (-3 / 2 : ℝ) < 0),
                abs_of_pos (by positivity : 0 < t ^ 2 / (4 * s))]
            ring
    calc k t s * |(-3 / 2 + t ^ 2 / (4 * s))|
        ≤ k t s * (3 / 2 + t ^ 2 / (4 * s)) := mul_le_mul_of_nonneg_left h_tri hk_pos.le
      _ = (3 / 2 : ℝ) * k t s + k t s * (t ^ 2 / (4 * s)) := by ring
  have h_int_rhs : IntegrableOn (fun s => (3 / 2 : ℝ) * k t s + k t s * (t ^ 2 / (4 * s)))
      (Ioi (0 : ℝ)) :=
    ((integrableOn_k ht).const_mul (3 / 2 : ℝ)).add (integrableOn_k_mul_inv ht)
  have h_int_lhs : IntegrableOn (fun s => s * |deriv (k t) s|) (Ioi (0 : ℝ)) := by
    refine h_int_rhs.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
    · have hcon : ContinuousOn (fun s => s * |k t s * (-3 / (2 * s) + t ^ 2 / (4 * s ^ 2))|)
          (Ioi (0 : ℝ)) := by
        unfold k
        intro s hs
        simp only [mem_Ioi] at hs
        refine ContinuousAt.continuousWithinAt ?_
        fun_prop (disch := positivity)
      exact hcon.aestronglyMeasurable measurableSet_Ioi |>.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
          simp only [deriv_k t (mem_Ioi.mp hs)])
    · rw [Real.norm_of_nonneg (mul_nonneg (mem_Ioi.mp hs).le (abs_nonneg _))]
      exact h_dom s hs
  calc ∫ s in Ioi (0 : ℝ), s * |deriv (k t) s|
      ≤ ∫ s in Ioi (0 : ℝ), ((3 / 2 : ℝ) * k t s + k t s * (t ^ 2 / (4 * s))) :=
        setIntegral_mono_on h_int_lhs h_int_rhs measurableSet_Ioi h_dom
    _ = (3 / 2 : ℝ) * (∫ s in Ioi (0 : ℝ), k t s) +
          ∫ s in Ioi (0 : ℝ), k t s * (t ^ 2 / (4 * s)) := by
        rw [integral_add ((integrableOn_k ht).const_mul _) (integrableOn_k_mul_inv ht),
            integral_const_mul]
    _ = (3 / 2 : ℝ) * 1 + 1 / 2 := by rw [integral_k ht, integral_k_mul_inv ht]
    _ = 2 := by norm_num

/-- Boundary decay at `0⁺`: `s · k_t(s) → 0` as `s → 0⁺`. -/
lemma tendsto_mul_k_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s => s * k t s) (𝓝[>] 0) (𝓝 0) := by
  let φ : ℝ → ℝ := fun s => t / (2 * √s)
  have h_top : Tendsto φ (𝓝[>] 0) atTop := by
    have hsqrt : Tendsto (fun s : ℝ => 2 * √s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := ((continuous_sqrt.continuousAt (x := 0)).tendsto.const_mul 2).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [mem_Ioi] at hs ⊢
        positivity
    exact Tendsto.const_mul_atTop ht (tendsto_inv_nhdsGT_zero.comp hsqrt)
  have h_lim : Tendsto (fun v : ℝ => (1 / √π) * (v * exp (-v ^ 2))) atTop (𝓝 0) := by
    have h_ev : ∀ᶠ v : ℝ in atTop, ‖v * exp (-v ^ 2)‖ ≤ v * exp (-v) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by linarith)
    have h1 : Tendsto (fun v : ℝ => v * exp (-v)) atTop (𝓝 0) := by
      simpa [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa using (squeeze_zero_norm' h_ev h1).const_mul (1 / √π)
  refine (h_lim.comp h_top).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mem_Ioi] at hs
  simp only [Function.comp_apply, φ, k_eq_inv_mul_sqrt hs]
  have harg : -((t / (2 * √s)) ^ 2) = -(t ^ 2 / (4 * s)) := by
    congr 1; rw [div_pow, mul_pow, sq_sqrt hs.le]; norm_num
  rw [harg]
  have hsq : √s ^ 2 = s := sq_sqrt hs.le
  field_simp
  ring

/-- Boundary decay at `+∞`: `s · k_t(s) → 0` as `s → ∞`. -/
lemma tendsto_mul_k_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s => s * k t s) atTop (𝓝 0) := by
  have h_ev : ∀ᶠ s : ℝ in atTop, ‖s * k t s‖ ≤ t / (2 * √π) * (√s)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg hs.le (k_pos ht hs).le), k_eq_inv_mul_sqrt hs]
    have hexp : exp (-(t ^ 2 / (4 * s))) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ t ^ 2 / (4 * s) := by positivity
      linarith
    have hsimp : s * (t / (2 * √π) * (s * √s)⁻¹ * exp (-(t ^ 2 / (4 * s)))) =
        t / (2 * √π) * (√s)⁻¹ * exp (-(t ^ 2 / (4 * s))) := by
      have hs0 : s ≠ 0 := hs.ne'
      have hsr0 : √s ≠ 0 := (sqrt_pos.mpr hs).ne'
      field_simp
      ring
    rw [hsimp]
    exact mul_le_of_le_one_right (by positivity) hexp
  have h_sqrt_top : Tendsto sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun s hs => by
      have h1 : √(max b 0 ^ 2) ≤ √s := sqrt_le_sqrt hs
      rw [sqrt_sq (le_max_right b 0)] at h1
      exact (le_max_left b 0).trans h1⟩
  have h_lim : Tendsto (fun s : ℝ => t / (2 * √π) * (√s)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp h_sqrt_top).const_mul (t / (2 * √π))
  exact squeeze_zero_norm' h_ev h_lim

end R263

end
