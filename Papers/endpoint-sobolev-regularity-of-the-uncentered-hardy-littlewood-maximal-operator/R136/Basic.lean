import Mathlib

/-!
# R136: Cantor Contact and Maximal Functions of BV Data — Basic Definitions

Defines:
* `ballAvg g z s`: integral average of `g` over `Metric.ball z s`.
* `apertureAvg α g s x`: aperture maximal average `sup_{|z - x| ≤ α s} ⨍_{B(z, s)} g`.
* `apertureMax α u x`: aperture maximal operator `M_α u (x) = sup_{s > 0} A_s |u| (x)`.
* `sphericalCap α e` and `capFraction α e`: the spherical cap fraction `p_α`.

Proves:
* `sphericalCap_eq_ball_of_ge_one` and `capFraction_eq_one_of_ge_one`: for `α ≥ 1`, `p_α = 1`.
* `capFraction_lt_one_of_lt_one`: for `d ≥ 1`, `‖e‖ = 1`, `0 < α < 1`, `p_α < 1`.
-/

noncomputable section

open MeasureTheory Metric Set Real

namespace R136

variable {d : ℕ}

/-- Integral average of a function `g : EuclideanSpace ℝ (Fin d) → ℝ` over the open ball
`B(z, s)` with respect to Lebesgue measure. -/
def ballAvg (g : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  (∫ y in ball z s, g y ∂volume) / (volume (ball z s)).toReal

/-- Aperture maximal average at scale `s` and aperture `α`:
`A_s g (x) = sup { ⨍_{B(z, s)} g | ‖z - x‖ ≤ α * s }`. -/
def apertureAvg (α : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup { ballAvg g z s | (z : EuclideanSpace ℝ (Fin d)) (_ : ‖z - x‖ ≤ α * s) }

/-- Aperture ball maximal function `M_α u (x) = sup_{s > 0} A_s |u| (x)`. -/
def apertureMax (α : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup { apertureAvg α (fun y => |u y|) s x | (s : ℝ) (_ : 0 < s) }

/-- The spherical cap `B(0, 1) ∩ {z | ⟪z, e⟫ > -α}`. -/
def sphericalCap (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ball 0 1 ∩ { z | @inner ℝ _ _ z e > -α }

/-- The spherical cap volume fraction `p_α = |B(0, 1) ∩ {z | ⟪z, e⟫ > -α}| / |B(0, 1)|`. -/
def capFraction (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume (sphericalCap α e)).toReal / (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-! ### Basic properties of `ballAvg` -/

lemma ballAvg_const (c : ℝ) (z : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s) :
    ballAvg (fun _ => c) z s = c := by
  unfold ballAvg
  have hpos : 0 < (volume (ball z s)).toReal := by
    refine ENNReal.toReal_pos ?_ ?_
    · exact (measure_ball_pos volume z hs).ne'
    · exact measure_ball_lt_top.ne
  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  field_simp [hpos.ne']

lemma ballAvg_mono {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (h₁ : IntegrableOn g₁ (ball z s) volume)
    (h₂ : IntegrableOn g₂ (ball z s) volume)
    (h : ∀ y ∈ ball z s, g₁ y ≤ g₂ y) :
    ballAvg g₁ z s ≤ ballAvg g₂ z s := by
  unfold ballAvg
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  exact setIntegral_mono_on h₁ h₂ measurableSet_ball h

lemma ballAvg_sub_abs_le {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (h₁ : IntegrableOn g₁ (ball z s) volume)
    (h₂ : IntegrableOn g₂ (ball z s) volume) :
    |ballAvg g₁ z s - ballAvg g₂ z s| ≤
      (∫ y in ball z s, |g₁ y - g₂ y| ∂volume) / (volume (ball z s)).toReal := by
  unfold ballAvg
  rw [← sub_div, abs_div, abs_of_nonneg ENNReal.toReal_nonneg]
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rw [← integral_sub h₁ h₂]
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := volume.restrict (ball z s)) (fun y => g₁ y - g₂ y)

/-! ### Properties of `sphericalCap` and `capFraction` -/

lemma sphericalCap_subset_ball (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    sphericalCap α e ⊆ ball 0 1 :=
  inter_subset_left

lemma measurableSet_sphericalCap (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (sphericalCap α e) := by
  refine measurableSet_ball.inter ?_
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) => @inner ℝ _ _ z e) :=
    continuous_id.inner continuous_const
  exact (isOpen_Ioi.preimage hcont).measurableSet

lemma sphericalCap_eq_ball_of_ge_one {α : ℝ} (hα : 1 ≤ α)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ ≤ 1) :
    sphericalCap α e = ball 0 1 := by
  ext z
  constructor
  · exact fun hz => hz.1
  · intro hz
    refine ⟨hz, ?_⟩
    have hz_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
    have hcs : |@inner ℝ _ _ z e| ≤ ‖z‖ * ‖e‖ := abs_real_inner_le_norm z e
    have hmul : ‖z‖ * ‖e‖ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg z) he
    have hgt : -@inner ℝ _ _ z e ≤ |@inner ℝ _ _ z e| := neg_le_abs _
    change -α < @inner ℝ _ _ z e
    linarith

/-- For `α ≥ 1` and `‖e‖ ≤ 1`, the spherical cap fraction is `1`. -/
theorem capFraction_eq_one_of_ge_one {α : ℝ} (hα : 1 ≤ α)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ ≤ 1) :
    capFraction α e = 1 := by
  unfold capFraction
  rw [sphericalCap_eq_ball_of_ge_one hα he]
  have hpos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  exact div_self hpos.ne'

lemma capFraction_nonneg (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    0 ≤ capFraction α e := by
  unfold capFraction
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma capFraction_le_one (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    capFraction α e ≤ 1 := by
  unfold capFraction
  refine div_le_one_of_le₀ ?_ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (sphericalCap_subset_ball α e))

/-- For `0 < α < 1` and a unit vector `e`, the spherical cap fraction is strictly less than `1`.
Witnessed by the nonempty open ball `B(-((1 + α)/2) • e, (1 - α)/4)` inside `B(0, 1) \ sphericalCap α e`. -/
theorem capFraction_lt_one_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    capFraction α e < 1 := by
  unfold capFraction
  set c : EuclideanSpace ℝ (Fin d) := (-(1 + α) / 2) • e
  set r : ℝ := (1 - α) / 4
  have hr : 0 < r := by
    simp only [r]
    linarith
  have hsub_ball : ball c r ⊆ ball 0 1 := by
    intro z hz
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hz
    have hc_norm : ‖c‖ = (1 + α) / 2 := by
      simp only [c, norm_smul, he, mul_one, Real.norm_eq_abs]
      rw [abs_of_neg (by linarith)]
      ring
    have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - c) c
    have hr_val : r = (1 - α) / 4 := rfl
    linarith
  have hdisj : Disjoint (ball c r) (sphericalCap α e) := by
    refine disjoint_left.mpr ?_
    intro z hz hcap
    rw [mem_ball, dist_eq_norm] at hz
    have hinner_eq : @inner ℝ _ _ z e = @inner ℝ _ _ (z - c) e + @inner ℝ _ _ c e := by
      rw [← inner_add_left, sub_add_cancel]
    have hinner_c : @inner ℝ _ _ c e = -(1 + α) / 2 := by
      simp only [c, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      ring
    have hinner_zc : @inner ℝ _ _ (z - c) e ≤ r := by
      calc @inner ℝ _ _ (z - c) e
          ≤ |@inner ℝ _ _ (z - c) e| := le_abs_self _
        _ ≤ ‖z - c‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ = ‖z - c‖ := by rw [he, mul_one]
        _ ≤ r := hz.le
    have hgt : @inner ℝ _ _ z e > -α := hcap.2
    have hr_val : r = (1 - α) / 4 := rfl
    linarith
  have hle_sum :
      volume (sphericalCap α e) + volume (ball c r) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    calc volume (sphericalCap α e) + volume (ball c r)
        = volume (sphericalCap α e ∪ ball c r) := by
            rw [measure_union hdisj.symm measurableSet_ball]
      _ ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
            measure_mono (union_subset (sphericalCap_subset_ball α e) hsub_ball)
  have hball_pos : 0 < (volume (ball c r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
  have hsum_real :
      (volume (sphericalCap α e)).toReal + (volume (ball c r)).toReal ≤
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top measure_ball_lt_top.ne
          (measure_mono (sphericalCap_subset_ball α e))) measure_ball_lt_top.ne]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne hle_sum
  have hunit_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  rw [div_lt_one hunit_pos]
  linarith

end R136
