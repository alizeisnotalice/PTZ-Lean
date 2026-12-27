import Caloric.ActualSurvivalDensity
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Actual Gaussian convolution semigroup by completing the spatial
square, preserving the exact generator-Δ kernel. This avoids a
conditional or a.e.-only semigroup premise in the potential argument.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace
namespace Caloric.Actual
open Set Filter Real MeasureTheory ProbabilityTheory

theorem heatKernel_translate_lintegral_one {n : ℕ} (x : Spatial n) {t : ℝ≥0} (ht : 0<t) :
    (∫⁻ y : Spatial n,ENNReal.ofReal (heatKernel (y-x) (t:ℝ)))=1 := by
  have h := freePosition_heatLaw (wienerLaw_actual n) x ht
  have h' := congrArg (fun μ : Measure (Spatial n)=>μ univ) h
  have hm : Measurable (fun p : SpatialPath n=>x+√(2:ℝ) • p t) :=
    physicalPos_variable_measurable x measurable_const
  rw [Measure.map_apply hm MeasurableSet.univ,
    preimage_univ,measure_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h'
  exact h'.symm

theorem spatial_heat_square_completion {n : ℕ} (x y : Spatial n) {s t : ℝ} (hs : 0<s) (ht : 0<t) :
    ‖x‖^2/(4*s)+‖y-x‖^2/(4*t)=
      ‖y‖^2/(4*(s+t))+‖x-(s/(s+t)) • y‖^2/(4*(s*t/(s+t))) := by
  have hst : 0<s+t := by positivity
  have hq : 0<s/(s+t) := by positivity
  rw [norm_sub_sq_real y x,norm_sub_sq_real x ((s/(s+t)) • y),
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hq,
    real_inner_comm y x]
  field_simp [hs.ne',ht.ne',hst.ne'] <;> ring

theorem heatKernel_product_square {n : ℕ} (x y : Spatial n) {s t : ℝ} (hs : 0<s) (ht : 0<t) :
    heatKernel x s*heatKernel (y-x) t=
      heatKernel y (s+t)*heatKernel (x-(s/(s+t)) • y) (s*t/(s+t)) := by
  have hst : 0<s+t := by positivity
  have hmid : 0<s*t/(s+t) := by positivity
  simp only [heatKernel,if_pos hs,if_pos ht,if_pos hst,if_pos hmid]
  have hp : (4*π*s)^(-(n:ℝ)/2)*(4*π*t)^(-(n:ℝ)/2)=
      (4*π*(s+t))^(-(n:ℝ)/2)*(4*π*(s*t/(s+t)))^(-(n:ℝ)/2) := by
    rw [←Real.mul_rpow (by positivity : 0≤4*π*s) (by positivity : 0≤4*π*t),
      ←Real.mul_rpow (by positivity : 0≤4*π*(s+t)) (by positivity : 0≤4*π*(s*t/(s+t)))]
    congr 1
    field_simp [hst.ne'] <;> ring
  have hex : -‖x‖^2/(4*s) + -‖y-x‖^2/(4*t)=
      -‖y‖^2/(4*(s+t)) + -‖x-(s/(s+t)) • y‖^2/(4*(s*t/(s+t))) := by
    simpa only [neg_div,←neg_add] using congrArg Neg.neg (spatial_heat_square_completion x y hs ht)
  calc
    _=((4*π*s)^(-(n:ℝ)/2)*(4*π*t)^(-(n:ℝ)/2))*
      (exp (-‖x‖^2/(4*s))*exp (-‖y-x‖^2/(4*t))) := by ring
    _=_ := by
      rw [hp,←Real.exp_add,hex,Real.exp_add]
      ring

/-- The actual heat semigroup identity at every physical point,
obtained directly by the exact completing-square formula and
Lebesgue mass one, no choice of a.e. convolution representatives. -/
theorem heatKernel_semigroup {n : ℕ} (y : Spatial n) {s t : ℝ} (hs : 0<s) (ht : 0<t) :
    (∫⁻ x : Spatial n,ENNReal.ofReal (heatKernel x s)*ENNReal.ofReal (heatKernel (y-x) t))=
      ENNReal.ofReal (heatKernel y (s+t)) := by
  let u : ℝ≥0 := ⟨s*t/(s+t),by positivity⟩
  have hu : 0<u := by change 0<s*t/(s+t);positivity
  let v : Spatial n := (s/(s+t)) • y
  have H (x : Spatial n) : ENNReal.ofReal (heatKernel x s)*ENNReal.ofReal (heatKernel (y-x) t)=
      ENNReal.ofReal (heatKernel y (s+t))*ENNReal.ofReal (heatKernel (x-v) (u:ℝ)) := by
    rw [←ENNReal.ofReal_mul (heatKernel_nonneg _ _),heatKernel_product_square x y hs ht,
      ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
    rfl
  simp_rw [H]
  have hM : Measurable (fun x : Spatial n=>ENNReal.ofReal (heatKernel (x-v) (u:ℝ))) :=
    ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
      ((measurable_id.sub measurable_const).prodMk measurable_const))
  rw [lintegral_const_mul _ hM,heatKernel_translate_lintegral_one v hu,mul_one]

/-- Genuine expectation of a nonnegative measurable test at positive
lag, expressed as the real physical kernel. -/
theorem heatExpectation_lintegral {n : ℕ} (x : Spatial n) {t : ℝ≥0} (ht : 0<t)
    {f : Spatial n→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p : SpatialPath n,f (physicalPos x t p) ∂wienerMeasure n)=
      ∫⁻ y : Spatial n,ENNReal.ofReal (heatKernel (y-x) (t:ℝ))*f y := by
  rw [←lintegral_map hf (physicalPos_variable_measurable x measurable_const)]
  change (∫⁻ y,f y ∂Measure.map (fun p : SpatialPath n=>x+√(2:ℝ) • p t) (wienerMeasure n))=_
  rw [freePosition_heatLaw (wienerLaw_actual n) x ht]
  exact lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp
    (heatKernel_measurable.comp ((measurable_id.sub measurable_const).prodMk measurable_const))) hf

/-- Same exact semigroup with two arbitrary spatial centers, using
literal translation inside the completed-square law. -/
theorem heatKernel_shifted_semigroup {n : ℕ} (x y : Spatial n) {s t : ℝ}
    (hs : 0<s) (ht : 0<t) :
    (∫⁻ u : Spatial n,ENNReal.ofReal (heatKernel (u-x) s)*ENNReal.ofReal (heatKernel (y-u) t))=
      ENNReal.ofReal (heatKernel (y-x) (s+t)) := by
  let h : ℝ≥0 := ⟨s*t/(s+t),by positivity⟩
  have hh : 0<h := by change 0<s*t/(s+t);positivity
  let v : Spatial n := x+(s/(s+t)) • (y-x)
  have H (u : Spatial n) : ENNReal.ofReal (heatKernel (u-x) s)*ENNReal.ofReal (heatKernel (y-u) t)=
      ENNReal.ofReal (heatKernel (y-x) (s+t))*ENNReal.ofReal (heatKernel (u-v) (h:ℝ)) := by
    rw [←ENNReal.ofReal_mul (heatKernel_nonneg _ _),show y-u=(y-x)-(u-x) by abel,
      heatKernel_product_square (u-x) (y-x) hs ht,
      ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
    have hshift : (u-x)-(s/(s+t)) • (y-x)=u-v := by unfold v;abel
    rw [hshift]
    rfl
  simp_rw [H]
  have hM : Measurable (fun u : Spatial n=>ENNReal.ofReal (heatKernel (u-v) (h:ℝ))) :=
    ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
      ((measurable_id.sub measurable_const).prodMk measurable_const))
  rw [lintegral_const_mul _ hM,heatKernel_translate_lintegral_one v hh,mul_one]

end Caloric.Actual
