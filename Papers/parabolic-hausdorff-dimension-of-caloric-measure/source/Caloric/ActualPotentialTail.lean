import Caloric.ActualPotentialGeometry
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral

/-! Uniform small local potentials for a genuinely s-dimensional
measure, s>n, from the actual annular estimate, plus a finite global
Bochner integral. No assumed bounded/continuous Green potential.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

def heatDecayConstant (n : ℕ) : ℝ := heatConstant n*gaussianPolynomialConstant n

theorem heatDecayConstant_pos (n : ℕ) : 0<heatDecayConstant n := by
  unfold heatDecayConstant
  exact mul_pos (heatConstant_pos _) (zero_lt_one.trans_le (gaussianPolynomialConstant_ge_one _))

def actualPotentialReal {n : ℕ} (μ : Measure (SpaceTime n)) (z : SpaceTime n) : ℝ :=
  ∫ w,heatSourceKernel z w ∂μ

theorem heatSource_far_bound {n : ℕ} {z w : SpaceTime n} {r : ℝ}
    (hr : 0<r) (h : r≤dist w z) : heatSourceKernel z w≤heatDecayConstant n/r^n := by
  have hd : 0<dist w z := hr.trans_le h
  have h' := heatSourceKernel_decay (dist_pos.mp hd).symm
  refine h'.trans ?_
  exact div_le_div_of_nonneg_left (heatDecayConstant_pos n).le (pow_pos hr _) (pow_le_pow_left₀ hr.le h _)

def uniformMassGrowth {n : ℕ} (μ : Measure (SpaceTime n)) (s : ℝ) (C : ℝ≥0∞) (R : ℝ) : Prop :=
  ∀ z, ∀ r : ℝ, 0 < r → r ≤ R → μ (ball z r)≤C*ENNReal.ofReal (r^s)

/-- The true local potential has the exact geometric-series bound at
all centers for which the original ball estimate is available. -/
theorem heatSource_local_bound {n : ℕ} (μ : Measure (SpaceTime n))
    {s : ℝ} (hs : (n:ℝ)<s) {C : ℝ≥0∞} {R : ℝ}
    (hG : uniformMassGrowth μ s C R) (z : SpaceTime n) {r : ℝ} (hr : 0<r) (hrR : r≤R) :
    (∫⁻ w in ball z r,ENNReal.ofReal (heatSourceKernel z w) ∂μ)≤
      (C*ENNReal.ofReal (heatDecayConstant n)*ENNReal.ofReal ((2:ℝ)^n*r^(s-(n:ℝ))))*
        (1-ENNReal.ofReal ((1/2:ℝ)^(s-(n:ℝ))))⁻¹ := by
  apply localPotential_dyadic_bound μ _ z hr n hs C (ENNReal.ofReal (heatDecayConstant n))
  · simp [heatSourceKernel_zero]
  · exact fun ρ hρ hρr=>hG z ρ hρ (hρr.trans hrR)
  · intro w hw
    have hd : 0<dist w z := dist_pos.mpr hw
    have h := heatSourceKernel_decay hw.symm
    rw [←ENNReal.ofReal_mul (heatDecayConstant_pos n).le]
    apply ENNReal.ofReal_le_ofReal
    have he : (dist w z)^(-(n:ℝ))=((dist w z)^n)⁻¹ := by
      rw [Real.rpow_neg hd.le,Real.rpow_natCast]
    rw [he,←div_eq_mul_inv]
    exact h

/-- Uniform integrable singularity tail from actual all-center
Frostman growth when s>n. -/
theorem heatSource_uniform_small_tail {n : ℕ} (μ : Measure (SpaceTime n))
    {s : ℝ} (hs : (n:ℝ)<s) {C : ℝ≥0∞} (hC : C≠∞)
    {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R) {ε : ℝ} (hε : 0<ε) :
    ∃ r>0,r≤R ∧ ∀ z : SpaceTime n,
      (∫⁻ w in ball z r,ENNReal.ofReal (heatSourceKernel z w) ∂μ)≤ENNReal.ofReal ε := by
  let α:=s-(n:ℝ)
  have hα : 0<α := sub_pos.mpr hs
  let θ := ENNReal.ofReal ((1/2:ℝ)^α)
  have hθ : θ<1 := by
    rw [←ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hInv : (1-θ)⁻¹≠∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hθ).ne'
  let K := C*ENNReal.ofReal (heatDecayConstant n)
  have hK : K≠∞ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hT : Tendsto (fun j : ℕ=>ENNReal.ofReal ((2:ℝ)^n*(potentialRadius R j)^α)) atTop (𝓝 0) := by
    have hP : Tendsto (fun x : ℝ=>x^α) (𝓝 0) (𝓝 0) := by
      have hp : ContinuousAt (fun x : ℝ=>x^α) 0 := (Real.continuous_rpow_const hα.le).continuousAt
      simpa [Real.zero_rpow hα.ne'] using hp.tendsto
    simpa using ENNReal.tendsto_ofReal ((hP.comp (potentialRadius_tendsto R)).const_mul ((2:ℝ)^n))
  have hLim : Tendsto (fun j : ℕ=>(K*ENNReal.ofReal ((2:ℝ)^n*(potentialRadius R j)^α))*(1-θ)⁻¹)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hT (Or.inr hK)) (Or.inr hInv)
  obtain ⟨j,hj⟩ := (hLim.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
  let r := potentialRadius R j
  have hr : 0<r := potentialRadius_pos hR j
  have hrR : r≤R := potentialRadius_le hR.le j
  exact ⟨r,hr,hrR,fun z=>(heatSource_local_bound μ hs hG z hr hrR).trans hj.le⟩

/-- Uniform globally bounded true potential and integrability of the
physical kernel at every center. Finiteness is deduced from its small
local tail and constant far bound against actual finite measure. -/
theorem heatSource_integrable_uniform {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {s : ℝ} (hs : (n:ℝ)<s) {C : ℝ≥0∞} (hC : C≠∞)
    {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R) :
    ∃ M : ℝ,0≤M ∧ ∀ z : SpaceTime n,Integrable (heatSourceKernel z) μ ∧
      0≤actualPotentialReal μ z ∧ actualPotentialReal μ z≤M := by
  obtain ⟨r,hr,hrR,hsmall⟩ := heatSource_uniform_small_tail μ hs hC hR hG (ε:=1) (by norm_num)
  let B := (1:ℝ≥0∞)+ENNReal.ofReal (heatDecayConstant n/r^n)*μ univ
  have hB : B≠∞ := by unfold B;finiteness
  refine ⟨B.toReal,ENNReal.toReal_nonneg,?_⟩
  intro z
  let f := heatSourceKernel z
  let g (w : SpaceTime n) := ENNReal.ofReal (f w)
  have hfar : ∀ᵐ w ∂μ.restrict (ball z r)ᶜ,g w≤ENNReal.ofReal (heatDecayConstant n/r^n) := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with w hw
    have hd : r≤dist w z := le_of_not_gt hw
    exact ENNReal.ofReal_le_ofReal (heatSource_far_bound hr hd)
  have hb : (∫⁻ w,g w ∂μ)≤B := by
    rw [←lintegral_add_compl g measurableSet_ball]
    apply add_le_add
    · simpa using hsmall z
    · calc
        _≤∫⁻ _ in (ball z r)ᶜ,ENNReal.ofReal (heatDecayConstant n/r^n) ∂μ := lintegral_mono_ae hfar
        _=ENNReal.ofReal (heatDecayConstant n/r^n)*μ (ball z r)ᶜ := by simp
        _≤_ := mul_le_mul_right (measure_mono (subset_univ _)) _
  have hfin : Integrable f μ := by
    refine ⟨(heatSourceKernel_measurable z).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have he : (fun w=>ENNReal.ofReal ‖f w‖)=g := by
      funext w
      unfold f g
      rw [Real.norm_of_nonneg (heatSourceKernel_nonneg z w)]
    rw [he]
    exact hb.trans_lt (lt_top_iff_ne_top.mpr hB)
  refine ⟨hfin,?_ ,?_⟩
  · exact integral_nonneg (heatSourceKernel_nonneg z)
  · have hI := ofReal_integral_eq_lintegral_ofReal hfin (ae_of_all _ (heatSourceKernel_nonneg z))
    have h := ENNReal.toReal_mono hB (hI.trans_le hb)
    simpa [actualPotentialReal,f,ENNReal.toReal_ofReal (integral_nonneg (heatSourceKernel_nonneg z))] using h

theorem actualPotentialReal_ofReal {n : ℕ} (μ : Measure (SpaceTime n)) (z : SpaceTime n)
    (h : Integrable (heatSourceKernel z) μ) :
    ENNReal.ofReal (actualPotentialReal μ z)=futurePotentialWeight μ z.1 (timeValue z.2) :=
  ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ (heatSourceKernel_nonneg z))

end Caloric.Actual
