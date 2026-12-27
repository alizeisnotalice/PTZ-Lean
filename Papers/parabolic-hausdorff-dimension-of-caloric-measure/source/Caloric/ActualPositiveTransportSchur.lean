import Caloric.ActualJointMeasureSlices
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! A reusable positive transport receiver on genuine joint measures.
Absolute continuity, finite slices, joint Borel disintegration and
Jensen are derived from the actual row domination. A true column
estimate on measurable nonnegative tests then gives the strong norm.
This lemma is not a substitute for proving either physical estimate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function

variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    [StandardBorelSpace X][Nonempty X]

theorem actual_positive_transport_energy (ρ:Measure (Y×X)) (ν:Measure Y)[SigmaFinite ν]
    (μ:Measure X){A:Y→ℝ≥0∞}(hA:Measurable A)(hAF:∀ᵐy∂ν,A y≠⊤)
    (hRow:ρ.fst≤ν.withDensity A){p:ℝ}(hp:1<p)(K:ℝ≥0∞)
    (hColumn:∀h:X→ℝ≥0∞,Measurable h→
      (∫⁻w,A w.1^(p-1)*h w.2∂ρ)≤K*(∫⁻x,h x∂μ))
    {f:X→ℝ≥0∞}(hf:Measurable f):
    ∃g:Y→ℝ≥0∞,Measurable g∧
      Measure.map Prod.fst (ρ.withDensity (f∘Prod.snd))=ν.withDensity g∧
      (∫⁻y,(g y)^p∂ν)≤K*(∫⁻x,(f x)^p∂μ) := by
  letI:SigmaFinite (ν.withDensity A):=SigmaFinite.withDensity_of_ne_top hAF
  letI:SigmaFinite ρ.fst:=Measure.sigmaFinite_of_le _ hRow
  have hAC:ρ.fst≪ν:=(Measure.absolutelyContinuous_of_le hRow).trans (withDensity_absolutelyContinuous _ _)
  let a:=ρ.fst.rnDeriv ν
  have ha:Measurable a:=Measure.measurable_rnDeriv _ _
  have hRow':ρ.fst=ν.withDensity a:=(Measure.withDensity_rnDeriv_eq _ _ hAC).symm
  have hLE:a≤ᵐ[ν] A := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite ha
    intro B hB hBfin
    rw [←withDensity_apply a hB,←withDensity_apply A hB,←hRow']
    exact hRow B
  let B:ℕ→ Set Y:=disjointed (spanningSets ρ.fst)
  have hB:∀i,MeasurableSet (B i):=MeasurableSet.disjointed (measurableSet_spanningSets _)
  have hDis:Pairwise (Disjoint on B):=disjoint_disjointed _
  have hCover:⋃i,B i=univ:=by unfold B;rw [iUnion_disjointed,iUnion_spanningSets]
  have hFin(i:ℕ):ρ.fst (B i)≠⊤:=
    ne_top_of_le_ne_top ((measure_spanningSets_lt_top ρ.fst i).ne)
      (measure_mono (disjointed_subset _ _))
  letI (i:ℕ):IsFiniteMeasure (jointOutputSlice ρ B i):=jointOutputSlice_isFinite ρ B hB hFin i
  let g:=jointSlicedAction ρ B a f
  have hg:Measurable g:=jointSlicedAction_measurable _ _ hB ha hf
  refine ⟨g,hg,actual_sliced_joint_density _ _ _ hB hDis hCover ha hRow' hf,?_⟩
  apply (actual_sliced_joint_energy ρ ν B hB hDis hCover ha hRow' hp hf).trans
  have hAER:∀ᵐw∂ρ,a w.1≤A w.1:=ae_of_ae_map measurable_fst.aemeasurable (hAC.ae_le hLE)
  apply (lintegral_mono_ae (show ∀ᵐw∂ρ,a w.1^(p-1)*f w.2^p≤A w.1^(p-1)*f w.2^p by
    filter_upwards [hAER] with w hw
    exact mul_le_mul' (ENNReal.rpow_le_rpow hw (by linarith)) le_rfl)).trans
  exact hColumn (fun x=>(f x)^p) (hf.pow_const _)

end Caloric.Actual
