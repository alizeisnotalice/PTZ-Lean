import Caloric.ActualKernelJensen
import Mathlib.Probability.Kernel.Disintegration.Integral

/-! Literal Jensen for a finite positive joint transport measure,
allowing singular diagonal transitions. The row is the genuine
Radon–Nikodym density of the output marginal, and Mathlib's actual
conditional kernel proves the input-dependent output density.
No product-density hypothesis on the joint law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open MeasureTheory ProbabilityTheory Function

variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [Nonempty X]

/-- Note the order: output coordinate first, input coordinate second. -/
def jointConditionalAction (ρ:Measure (Y×X)) [IsFiniteMeasure ρ]
    (a:Y→ℝ≥0∞) (f:X→ℝ≥0∞) (y:Y) : ℝ≥0∞ :=
  a y*(∫⁻ x,f x ∂ρ.condKernel y)

lemma jointConditionalAction_measurable (ρ:Measure (Y×X)) [IsFiniteMeasure ρ]
    {a:Y→ℝ≥0∞} (ha:Measurable a) {f:X→ℝ≥0∞} (hf:Measurable f) :
    Measurable (jointConditionalAction ρ a f) := by
  unfold jointConditionalAction
  exact ha.mul (show Measurable (fun y=>∫⁻x,f x ∂ρ.condKernel y) from
    (hf.comp measurable_snd).lintegral_kernel_prod_right')

theorem actual_joint_conditional_density (ρ:Measure (Y×X)) [IsFiniteMeasure ρ]
    (ν:Measure Y) {a:Y→ℝ≥0∞} (ha:Measurable a) (hRow:ρ.fst=ν.withDensity a)
    {f:X→ℝ≥0∞} (hf:Measurable f) :
    Measure.map Prod.fst (ρ.withDensity (f∘Prod.snd))=
      ν.withDensity (jointConditionalAction ρ a f) := by
  have hA := jointConditionalAction_measurable ρ ha hf
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg measurable_fst]
  change (∫⁻w,(g∘Prod.fst) w∂ρ.withDensity (f∘Prod.snd))=
    ∫⁻y,g y∂ν.withDensity (jointConditionalAction ρ a f)
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf.comp measurable_snd)
    (hg.comp measurable_fst),lintegral_withDensity_eq_lintegral_mul _ hA hg]
  let F (w:Y×X) := f w.2*g w.1
  have hF:Measurable F := (hf.comp measurable_snd).mul (hg.comp measurable_fst)
  change (∫⁻w,F w ∂ρ)=∫⁻y,jointConditionalAction ρ a f y*g y ∂ν
  rw [←Measure.lintegral_condKernel hF,hRow]
  have hK : Measurable (fun y=>∫⁻x,F (y,x) ∂ρ.condKernel y) := hF.lintegral_kernel_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ ha hK]
  apply lintegral_congr
  intro y
  unfold jointConditionalAction
  have he : (∫⁻x,F (y,x) ∂ρ.condKernel y)=(∫⁻x,f x ∂ρ.condKernel y)*g y :=
    by
      change (∫⁻x,f x*g y∂ρ.condKernel y)=(∫⁻x,f x∂ρ.condKernel y)*g y
      exact lintegral_mul_const _ hf
  change a y*(∫⁻x,F (y,x)∂ρ.condKernel y)=
    a y*(∫⁻x,f x∂ρ.condKernel y)*g y
  rw [he]
  ring

lemma actual_conditional_probability_Jensen (ρ:Measure (Y×X)) [IsFiniteMeasure ρ]
    (y:Y) {p:ℝ} (hp:1<p) {f:X→ℝ≥0∞} (hf:Measurable f) :
    (∫⁻x,f x ∂ρ.condKernel y)^p≤∫⁻x,f x^p ∂ρ.condKernel y := by
  have h := actual_weighted_Jensen (α:=X) hp (ρ.condKernel y)
    (k:=fun _=>1) measurable_const hf
  simpa only [one_mul,lintegral_const,measure_univ,mul_one,ENNReal.one_rpow] using h

/-- True integrated conditional Jensen with the weighted-column
factor a(y)^(p−1), valid even in the presence of atoms on diagonal. -/
theorem actual_joint_conditional_energy (ρ:Measure (Y×X)) [IsFiniteMeasure ρ]
    (ν:Measure Y) {a:Y→ℝ≥0∞} (ha:Measurable a) (hRow:ρ.fst=ν.withDensity a)
    {p:ℝ} (hp:1<p) {f:X→ℝ≥0∞} (hf:Measurable f) :
    (∫⁻ y,(jointConditionalAction ρ a f y)^p ∂ν)≤
      ∫⁻ w,a w.1^(p-1)*f w.2^p ∂ρ := by
  have hp0:0<p:=zero_lt_one.trans hp
  have h1:0≤p-1:=by linarith
  let G (w:Y×X) := a w.1^(p-1)*f w.2^p
  have hG:Measurable G := ((ha.pow_const _).comp measurable_fst).mul
    ((hf.pow_const _).comp measurable_snd)
  have hUpper (y:Y) : (jointConditionalAction ρ a f y)^p≤
      a y*(∫⁻ x,G (y,x) ∂ρ.condKernel y) := by
    unfold jointConditionalAction
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    apply (mul_le_mul_right (actual_conditional_probability_Jensen ρ y hp hf) _).trans_eq
    have he : a y^p=a y^(p-1)*a y := by
      calc
        _=(a y)^((p-1)+1):=by congr 1 <;> ring
        _=(a y)^(p-1)*(a y)^(1:ℝ):=
          ENNReal.rpow_add_of_nonneg _ _ h1 (by norm_num)
        _=_:=by rw [ENNReal.rpow_one]
    change a y^p*(∫⁻x,f x^p ∂ρ.condKernel y)=_
    change a y^p*(∫⁻x,f x^p∂ρ.condKernel y)=
      a y*(∫⁻x,a y^(p-1)*f x^p∂ρ.condKernel y)
    rw [lintegral_const_mul _ (hf.pow_const _),he]
    ring
  apply (lintegral_mono hUpper).trans_eq
  have hK : Measurable (fun y=>∫⁻x,G (y,x) ∂ρ.condKernel y) := hG.lintegral_kernel_prod_right'
  change (∫⁻y,(a*(fun y=>∫⁻x,G (y,x)∂ρ.condKernel y)) y∂ν)=∫⁻w,G w∂ρ
  rw [←lintegral_withDensity_eq_lintegral_mul _ ha hK,←hRow]
  exact Measure.lintegral_condKernel hG

end Caloric.Actual
