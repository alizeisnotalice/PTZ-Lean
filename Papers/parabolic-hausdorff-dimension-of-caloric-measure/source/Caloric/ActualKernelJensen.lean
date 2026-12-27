import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

/-! General actual nonnegative kernel receiver for the disintegration/
Jensen step in Lemmas 6 and 7. Uses weighted Hölder on genuine measures,
then Tonelli, with all possible zero/infinite values treated in ENNReal. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Real Function

variable {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem actual_weighted_Jensen {p:ℝ} (hp:1<p) (μ:Measure α)
    {k f:α→ℝ≥0∞} (hk:Measurable k) (hf:Measurable f) :
    (∫⁻ x,k x*f x ∂μ)^p≤
      (∫⁻ x,k x ∂μ)^(p-1)*(∫⁻ x,k x*(f x)^p ∂μ) := by
  let q := p/(p-1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  let ν := μ.withDensity k
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf.aemeasurable
    (measurable_const (a:=1) : Measurable (fun _:α=>(1:ℝ≥0∞))).aemeasurable
  change (∫⁻ x,f x*1 ∂ν)≤(∫⁻ x,f x^p ∂ν)^(1/p)*(∫⁻ x,(1:ℝ≥0∞)^q ∂ν)^(1/q) at h
  simp only [mul_one,ENNReal.one_rpow,lintegral_const,one_mul] at h
  have he : (1/p)*p=1 := by field_simp [ne_of_gt hpq.pos]
  have he' : (1/q)*p=p-1 := by
    unfold q
    field_simp [ne_of_gt hpq.pos,ne_of_gt hpq.sub_one_pos] <;> ring
  have hP := ENNReal.rpow_le_rpow h hpq.pos.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    he,he',ENNReal.rpow_one,mul_comm] at hP
  unfold ν at hP
  rw [lintegral_withDensity_eq_lintegral_mul μ hk hf,
    lintegral_withDensity_eq_lintegral_mul μ hk (hf.pow_const _),
    withDensity_apply _ MeasurableSet.univ] at hP
  simpa only [Measure.restrict_univ,Pi.mul_apply] using hP

def kernelRow (μ:Measure α) (K:α→β→ℝ≥0∞) (t:β) : ℝ≥0∞ := ∫⁻ s,K s t ∂μ
def kernelAction (μ:Measure α) (K:α→β→ℝ≥0∞) (f:α→ℝ≥0∞) (t:β) : ℝ≥0∞ :=
  ∫⁻ s,K s t*f s ∂μ

def kernelWeightedColumn (μ:Measure α) (ν:Measure β) (K:α→β→ℝ≥0∞)
    (p:ℝ) (s:α) : ℝ≥0∞ := ∫⁻ t,K s t*(kernelRow μ K t)^(p-1) ∂ν

theorem kernelRow_measurable (μ:Measure α) [SFinite μ] {K:α→β→ℝ≥0∞}
    (hK:Measurable (uncurry K)) : Measurable (kernelRow μ K) := by
  unfold kernelRow
  exact (hK.comp measurable_swap).lintegral_prod_right'

theorem kernelAction_measurable (μ:Measure α) [SFinite μ] {K:α→β→ℝ≥0∞}
    (hK:Measurable (uncurry K)) {f:α→ℝ≥0∞} (hf:Measurable f) :
    Measurable (kernelAction μ K f) := by
  unfold kernelAction
  exact ((hK.comp measurable_swap).mul (hf.comp measurable_snd)).lintegral_prod_right'

theorem kernelWeightedColumn_measurable (μ:Measure α) [SFinite μ] (ν:Measure β) [SFinite ν]
    {K:α→β→ℝ≥0∞} (hK:Measurable (uncurry K)) (p:ℝ) :
    Measurable (kernelWeightedColumn μ ν K p) := by
  unfold kernelWeightedColumn
  exact (hK.mul (((kernelRow_measurable μ hK).pow_const (p-1)).comp measurable_snd)).lintegral_prod_right'

/-- A full actual positive-kernel Lp estimate before the application-specific
row/column bounds. No stochastic independence or contractivity premise. -/
theorem actual_kernel_weighted_energy (μ:Measure α) [SFinite μ] (ν:Measure β) [SFinite ν]
    {K:α→β→ℝ≥0∞} (hK:Measurable (uncurry K))
    {p:ℝ} (hp:1<p) {f:α→ℝ≥0∞} (hf:Measurable f) :
    ∫⁻ t,(kernelAction μ K f t)^p ∂ν≤
      ∫⁻ s,(f s)^p*kernelWeightedColumn μ ν K p s ∂μ := by
  let A := kernelRow μ K
  have hA : Measurable A := kernelRow_measurable μ hK
  have hKt (t:β) : Measurable (fun s=>K s t) :=
    hK.comp (measurable_id.prodMk measurable_const)
  have hKs (s:α) : Measurable (K s) :=
    hK.comp (measurable_const.prodMk measurable_id)
  let H (t:β) (s:α) := A t^(p-1)*(K s t*(f s)^p)
  have hH : Measurable (uncurry H) :=
    ((hA.pow_const _).comp measurable_fst).mul
      ((hK.comp measurable_swap).mul ((hf.pow_const _).comp measurable_snd))
  apply (lintegral_mono (fun t=>actual_weighted_Jensen hp μ (hKt t) hf)).trans
  change ∫⁻ t,A t^(p-1)*(∫⁻ s,K s t*(f s)^p ∂μ) ∂ν≤_
  have h1 : (∫⁻ t,A t^(p-1)*(∫⁻ s,K s t*(f s)^p ∂μ) ∂ν)=
      ∫⁻ t,∫⁻ s,H t s ∂μ ∂ν := by
    apply lintegral_congr
    intro t
    unfold H
    exact (lintegral_const_mul (A t^(p-1)) (show Measurable (fun s=>K s t*(f s)^p) from (hKt t).mul (hf.pow_const _))).symm
  rw [h1,lintegral_lintegral_swap hH.aemeasurable]
  unfold kernelWeightedColumn
  apply le_of_eq
  apply lintegral_congr
  intro s
  have hs : Measurable (fun t=>K s t*A t^(p-1)) := (hKs s).mul (hA.pow_const _)
  rw [←lintegral_const_mul _ hs]
  apply lintegral_congr
  intro t
  unfold H
  ac_rfl

theorem actual_kernel_column_energy (μ:Measure α) [SFinite μ] (ν:Measure β) [SFinite ν]
    {K:α→β→ℝ≥0∞} (hK:Measurable (uncurry K))
    {p:ℝ} (hp:1<p) {f:α→ℝ≥0∞} (hf:Measurable f) {C:ℝ≥0∞}
    (hC:∀ᵐ s ∂μ,kernelWeightedColumn μ ν K p s≤C) :
    ∫⁻ t,(kernelAction μ K f t)^p ∂ν≤C*(∫⁻ s,(f s)^p ∂μ) := by
  apply (actual_kernel_weighted_energy μ ν hK hp hf).trans
  rw [←lintegral_const_mul _ (hf.pow_const _)]
  apply lintegral_mono_ae
  filter_upwards [hC] with s hs
  rw [mul_comm C]
  exact mul_le_mul_right hs _

end Caloric.Actual
