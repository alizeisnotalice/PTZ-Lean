import Caloric.ActualJWInfinityAnchorLaw
import Mathlib.Topology.UrysohnsBounded
import Mathlib.MeasureTheory.Measure.Regular

/-! Actual separated compact-part weak limit transfer. Continuous
Urysohn cutoffs identify all restricted integrals exactly by genuine
support, so finite-pole inequalities pass to the actual infinity
law without a discontinuous-indicator convergence assumption. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real
set_option maxHeartbeats 1500000

theorem jwInfinityLawAt_supported {K:Set ℂ}(hK:IsCompact K)(a:ℂ):
    jwInfinityLawAt K a Kᶜ=0:=by
  let T:ℂ→ℂ:=fun w=>a+w
  have hT:Measurable T:=(continuous_const.add continuous_id).measurable
  unfold jwInfinityLawAt
  rw [Measure.map_apply hT hK.isClosed.measurableSet.compl]
  exact jwInfinityChartLaw_supported (jwInfinityChart_open_compact (jwShiftCompact_compact hK a))

theorem jwComplexExit_exterior_supported {K:Set ℂ}(hK:IsClosed K){z:ℂ}(hz:z∉K):
    jwComplexExit Kᶜ z Kᶜ=0:=by
  apply measure_mono_null (t:=(frontier Kᶜ)ᶜ)
  · intro w hw hF
    have H:w∉Kᶜ:=by
      rw [frontier,hK.isOpen_compl.interior_eq] at hF
      exact hF.2
    exact H hw
  · exact jwComplexExit_frontier_full hK.isOpen_compl hz

theorem jw_restrict_test_cutoff (μ:Measure ℂ)
    {A G:Set ℂ}(hG:MeasurableSet G)(hDis:Disjoint A G)
    (hSupp:μ (A∪G)ᶜ=0)(χ f:ℂ→ᵇℝ)
    (hA:EqOn χ 0 A)(hOne:EqOn χ 1 G):
    (∫w,(χ*f) w∂μ)=∫w,f w∂μ.restrict G:=by
  rw [←integral_indicator hG]
  apply integral_congr_ae
  filter_upwards [ae_iff.mpr hSupp] with w hw
  rcases hw with hw|hw
  · have hNot:w∉G:=fun h=>Set.disjoint_left.mp hDis hw h
    simp [hA hw,Set.indicator_of_notMem hNot]
  · simp [hOne hw,Set.indicator_of_mem hw]

theorem jw_restrict_test_limit {A G:Set ℂ}
    (hA:IsClosed A)(hG:IsClosed G)(hDis:Disjoint A G)
    (μ:ℕ→Measure ℂ)(ν:Measure ℂ)
    (hμ:∀ᶠj in atTop,μ j (A∪G)ᶜ=0)(hν:ν (A∪G)ᶜ=0)
    (hWeak:∀f:ℂ→ᵇℝ,Tendsto (fun j=>∫w,f w∂μ j) atTop (𝓝 (∫w,f w∂ν)))
    (f:ℂ→ᵇℝ):
    Tendsto (fun j=>∫w,f w∂(μ j).restrict G) atTop (𝓝 (∫w,f w∂ν.restrict G)):=by
  obtain ⟨χ,hχA,hχG,_⟩:=exists_bounded_zero_one_of_closed hA hG hDis
  have H:=hWeak (χ*f)
  rw [jw_restrict_test_cutoff ν hG.measurableSet hDis hν χ f hχA hχG] at H
  exact H.congr' (hμ.mono fun j hj=>jw_restrict_test_cutoff (μ j) hG.measurableSet hDis hj χ f hχA hχG)

theorem jw_restrict_mass_limit {A G:Set ℂ}
    (hA:IsClosed A)(hG:IsClosed G)(hDis:Disjoint A G)
    (μ:ℕ→Measure ℂ)(ν:Measure ℂ)
    (hμ:∀ᶠj in atTop,μ j (A∪G)ᶜ=0)(hν:ν (A∪G)ᶜ=0)
    (hWeak:∀f:ℂ→ᵇℝ,Tendsto (fun j=>∫w,f w∂μ j) atTop (𝓝 (∫w,f w∂ν))):
    Tendsto (fun j=>(μ j).real G) atTop (𝓝 (ν.real G)):=by
  have H:=jw_restrict_test_limit hA hG hDis μ ν hμ hν hWeak (1:ℂ→ᵇℝ)
  change Tendsto (fun j=>∫w,(1:ℝ)∂(μ j).restrict G) atTop (𝓝 (∫w,(1:ℝ)∂ν.restrict G)) at H
  simpa [Measure.real,Measure.restrict_apply MeasurableSet.univ] using H

theorem jw_weak_restricted_test_order {A B G:Set ℂ}
    (hA:IsClosed A)(hB:IsClosed B)(hG:IsClosed G)
    (hAG:Disjoint A G)(hBG:Disjoint B G)
    (μ ν:ℕ→Measure ℂ)(μLim νLim:Measure ℂ)
    (hμFin:∀j,IsFiniteMeasure (μ j))(hνFin:∀j,IsFiniteMeasure (ν j))
    (hμSupp:∀ᶠj in atTop,μ j (A∪G)ᶜ=0)(hνSupp:∀ᶠj in atTop,ν j (B∪G)ᶜ=0)
    (hμLim:μLim (A∪G)ᶜ=0)(hνLim:νLim (B∪G)ᶜ=0)
    (hμW:∀f:ℂ→ᵇℝ,Tendsto (fun j=>∫w,f w∂μ j) atTop (𝓝 (∫w,f w∂μLim)))
    (hνW:∀f:ℂ→ᵇℝ,Tendsto (fun j=>∫w,f w∂ν j) atTop (𝓝 (∫w,f w∂νLim)))
    (hComp:∀ᶠj in atTop,(μ j).restrict G≤(ν j).restrict G)
    (f:ℂ→ᵇℝ)(hf:∀w,0≤f w):
    (∫w,f w∂μLim.restrict G)≤∫w,f w∂νLim.restrict G:=by
  have hTμ:=jw_restrict_test_limit hA hG hAG μ μLim hμSupp hμLim hμW f
  have hTν:=jw_restrict_test_limit hB hG hBG ν νLim hνSupp hνLim hνW f
  apply le_of_tendsto_of_tendsto hTμ hTν
  filter_upwards [hComp] with j hj
  letI:=hνFin j
  have hInt:Integrable f ((ν j).restrict G):=
    Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun w=>f.norm_coe_le_norm w)
  exact integral_mono_measure hj (ae_of_all _ hf) hInt

theorem jw_weak_selected_mass_order {A B G:Set ℂ}
    (hA:IsClosed A)(hB:IsClosed B)(hG:IsClosed G)
    (hAG:Disjoint A G)(hBG:Disjoint B G)
    (μ ν:ℕ→Measure ℂ)(μLim νLim:Measure ℂ)
    (hμSupp:∀ᶠj in atTop,μ j (A∪G)ᶜ=0)(hνSupp:∀ᶠj in atTop,ν j (B∪G)ᶜ=0)
    (hμLim:μLim (A∪G)ᶜ=0)(hνLim:νLim (B∪G)ᶜ=0)
    (hμW:∀f:ℂ→ᵇℝ,Tendsto (fun j=>∫w,f w∂μ j) atTop (𝓝 (∫w,f w∂μLim)))
    (hνW:∀f:ℂ→ᵇℝ,Tendsto (fun j=>∫w,f w∂ν j) atTop (𝓝 (∫w,f w∂νLim)))
    (c:ℝ)(hComp:∀ᶠj in atTop,c*(μ j).real A≤(ν j).real B):
    c*μLim.real A≤νLim.real B:=by
  have hTμ:=jw_restrict_mass_limit hG hA hAG.symm μ μLim
    (hμSupp.mono fun j hj=>by simpa only [union_comm] using hj)
    (by simpa only [union_comm] using hμLim) hμW
  have hTν:=jw_restrict_mass_limit hG hB hBG.symm ν νLim
    (hνSupp.mono fun j hj=>by simpa only [union_comm] using hj)
    (by simpa only [union_comm] using hνLim) hνW
  exact le_of_tendsto_of_tendsto (hTμ.const_mul c) hTν hComp

end Caloric.Actual
