import Caloric.ActualFuturePotential
import Caloric.ActualHeatDecay

/-! Uniform small-step deterministic potential defect outside a real
parabolic distance neighborhood of its source. Third decay order is
enough to make the accumulated error vanish under O(h^-1) grid
steps; no assumed caloric martingale. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

def heatTailConstant (n : ℕ) : ℝ := heatConstant n*gaussianPolynomialConstant (n+3)

theorem heatTailConstant_pos (n : ℕ) : 0<heatTailConstant n := by
  unfold heatTailConstant
  exact mul_pos (heatConstant_pos _) (zero_lt_one.trans_le (gaussianPolynomialConstant_ge_one _))

theorem heatKernel_small_spatial_tail {n : ℕ} (x : Spatial n) {u h δ : ℝ}
    (hδ : 0<δ) (hh : 0<h) (hu : u≤h) (hx : δ≤‖x‖) :
    heatKernel x u≤heatTailConstant n*(√h)^3/δ^(n+3) := by
  by_cases hU : 0<u
  · let R := max ‖x‖ (√u)
    have hR : δ≤R := hx.trans (le_max_left _ _)
    have hs : 0<√u := sqrt_pos.mpr hU
    have hb := heatKernel_polynomial_decay x hU 3 0
    simp only [Nat.add_zero,pow_zero,mul_one] at hb
    change R^(n+3)*(heatKernel x u/(√u)^3)≤heatTailConstant n at hb
    have hp : 0<(√u)^3 := by positivity
    have hmul : R^(n+3)*heatKernel x u≤heatTailConstant n*(√u)^3 := by
      apply (div_le_iff₀ hp).mp
      convert hb using 1 <;> ring
    have hD : δ^(n+3)≤R^(n+3) := pow_le_pow_left₀ hδ.le hR _
    have hS : (√u)^3≤(√h)^3 := pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hu) _
    apply (le_div_iff₀ (pow_pos hδ _)).mpr
    calc
      _≤R^(n+3)*heatKernel x u := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hD (heatKernel_nonneg _ _)
      _≤heatTailConstant n*(√u)^3 := hmul
      _≤_ := mul_le_mul_of_nonneg_left hS (heatTailConstant_pos _).le
  · rw [heatKernel,if_neg hU]
    exact div_nonneg (mul_nonneg (heatTailConstant_pos n).le (by positivity)) (by positivity)

/-- The actual source contribution passed in one deterministic step
when the starting space-time point is at least δ away from every
point of the source carrier, and the step is shorter than δ². -/
theorem futurePotential_passed_source_bound {n : ℕ} (μ : Measure (SpaceTime n))
    {K : Set (SpaceTime n)} (hK : μ Kᶜ=0)
    (x : Spatial n) (t : ℝ) {h : ℝ≥0} (hh : 0<h) {δ : ℝ} (hδ : 0<δ)
    (hsmall : √(h:ℝ)<δ)
    (hsep : ∀ w∈K,δ≤dist w (paraMake (x,t))) :
    (∫⁻ w in passedSource t h,heatWeight (w.1-x) (timeValue w.2-t) ∂μ)≤
      ENNReal.ofReal (heatTailConstant n*(√(h:ℝ))^3/δ^(n+3))*μ univ := by
  let A := passedSource (n:=n) t h
  let g (w : SpaceTime n) := heatWeight (w.1-x) (timeValue w.2-t)
  let C := ENNReal.ofReal (heatTailConstant n*(√(h:ℝ))^3/δ^(n+3))
  have hKe : ∀ᵐ w ∂μ,w∈K := ae_iff.mpr hK
  have hh' : 0<(h:ℝ) := by exact_mod_cast hh
  have hbound : ∀ᵐ w ∂μ.restrict A,g w≤C := by
    filter_upwards [ae_restrict_of_ae hKe,ae_restrict_mem (passedSource_measurable t h)] with w hw hAw
    have hlag : timeValue w.2-t≤(h:ℝ) := by
      change timeValue w.2≤t+(h:ℝ) at hAw
      linarith
    by_cases hp : 0<timeValue w.2-t
    · have hd := hsep w hw
      rw [parabolic_dist] at hd
      change δ≤max ‖w.1-x‖ (√|timeValue w.2-t|) at hd
      rw [abs_of_pos hp] at hd
      have hs := (sqrt_le_sqrt hlag).trans_lt hsmall
      have hx : δ≤‖w.1-x‖ := (le_max_iff.mp hd).resolve_right (not_le_of_gt hs)
      exact ENNReal.ofReal_le_ofReal (heatKernel_small_spatial_tail (w.1-x) hδ hh' hlag hx)
    · have hneg : ¬t<timeValue w.2 := by linarith
      simp [g,heatWeight,heatKernel,hneg,C]
  calc
    _≤∫⁻ _ in A,C ∂μ := lintegral_mono_ae hbound
    _=C*μ A := by simp
    _≤_ := mul_le_mul_right (measure_mono (subset_univ A)) C

end Caloric.Actual
