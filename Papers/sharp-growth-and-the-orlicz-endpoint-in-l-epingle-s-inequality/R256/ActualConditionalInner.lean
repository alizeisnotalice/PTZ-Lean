import R256.ActualGundyGoodSets
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! True bounded adapted Hilbert test pullout under Bochner conditional
expectation, proven by bounded simple-function approximation and
genuine set integrals. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal InnerProductSpace BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actual_inner_integrable_bdd (μ : @Measure Ω m0)
    (v g : Ω→H) (hv : AEStronglyMeasurable v μ) (hg : Integrable g μ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ,‖v x‖≤B) :
    Integrable (fun x=>⟪v x,g x⟫_ℝ) μ := by
  apply (hg.norm.const_mul B).mono' (hv.inner hg.aestronglyMeasurable)
  filter_upwards [hB] with x hx
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem actual_condExp_integral_inner_simple (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (v : @SimpleFunc Ω m H) (g : Ω→H) (hg : Integrable g μ) :
    (∫ x,⟪v x,μ[g|m] x⟫_ℝ ∂μ)=∫ x,⟪v x,g x⟫_ℝ ∂μ := by
  let cv : Ω→H := @SimpleFunc.toFun Ω m H v
  let R := @SimpleFunc.range Ω H m v
  have hset (c:H) : MeasurableSet[m] (cv ⁻¹' {c}) := @SimpleFunc.measurableSet_preimage Ω H m v _
  have hEq (h : Ω→H) (x:Ω) :
      ⟪cv x,h x⟫_ℝ=∑ c∈R,(cv ⁻¹' {c}).indicator (fun x=>⟪c,h x⟫_ℝ) x := by
    rw [Finset.sum_eq_single (cv x)]
    · simp
    · intro c hc hne
      have hh : x∉cv ⁻¹' {c} := by intro hh; exact hne (Eq.symm hh)
      simp [hh]
    · intro hc
      exact False.elim (hc (@SimpleFunc.mem_range_self Ω H m v x))
  have hInt (h : Ω→H) (hh : Integrable h μ) (c:H) :
      Integrable ((cv ⁻¹' {c}).indicator (fun x=>⟪c,h x⟫_ℝ)) μ :=
    ((innerSL ℝ c).integrable_comp hh).indicator (hm _ (hset c))
  change (∫ x,⟪cv x,μ[g|m] x⟫_ℝ ∂μ)=∫ x,⟪cv x,g x⟫_ℝ ∂μ
  simp_rw [hEq]
  rw [integral_finset_sum _ (fun c _=>hInt _ integrable_condExp c),
      integral_finset_sum _ (fun c _=>hInt _ hg c)]
  apply Finset.sum_congr rfl
  intro c _
  rw [integral_indicator (hm _ (hset c)),integral_indicator (hm _ (hset c))]
  change (∫ x in cv ⁻¹' {c},(innerSL ℝ c) (μ[g|m] x) ∂μ)=
    ∫ x in cv ⁻¹' {c},(innerSL ℝ c) (g x) ∂μ
  rw [(innerSL ℝ c).integral_comp_comm integrable_condExp.integrableOn,
    (innerSL ℝ c).integral_comp_comm hg.integrableOn,setIntegral_condExp hm hg (hset c)]

/-- Bounded test pullout, with only a.e. norm bound on the actual
adapted vector; no independence assumption between the vector and
the conditional sample. -/
theorem actual_condExp_integral_inner_bdd (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (v g : Ω→H) (hv : StronglyMeasurable[m] v) (hg : Integrable g μ)
    {B:ℝ} (hB : 0≤B) (hvb : ∀ᵐ x ∂μ,‖v x‖≤B) :
    (∫ x,⟪v x,μ[g|m] x⟫_ℝ ∂μ)=∫ x,⟪v x,g x⟫_ℝ ∂μ := by
  let V := hv.approxBounded B
  have hV (n:ℕ) := StronglyMeasurable.norm_approxBounded_le hv hB n
  have hlim := StronglyMeasurable.tendsto_approxBounded_ae hv hvb
  have hConv (h : Ω→H) (hh : Integrable h μ) :
      Tendsto (fun n=>∫ x,⟪V n x,h x⟫_ℝ ∂μ) atTop (𝓝 (∫ x,⟪v x,h x⟫_ℝ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x=>B*‖h x‖)
    · intro n
      exact ((V n).stronglyMeasurable.mono hm).aestronglyMeasurable.inner hh.aestronglyMeasurable
    · exact hh.norm.const_mul B
    · intro n
      exact Eventually.of_forall (fun x=>(norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hV n x) (norm_nonneg _)))
    · filter_upwards [hlim] with x hx
      exact hx.inner tendsto_const_nhds
  have h1 := hConv (μ[g|m]) integrable_condExp
  have h2 := hConv g hg
  have he (n:ℕ) := actual_condExp_integral_inner_simple μ hm (V n) g hg
  simp_rw [he] at h1
  exact tendsto_nhds_unique h1 h2

end
end R256.Actual
