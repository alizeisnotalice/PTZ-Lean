import Caloric.ActualJWWeakPartTransfer

/-! Actual finite Borel measure order from positivity tests,
using true compact inner and open outer regularity and bounded
Urysohn functions. Applies to the weak restricted limit theorem. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory

theorem jw_measure_order_of_nonnegative_tests (μ ν:Measure ℂ)
    [IsFiniteMeasure μ][IsFiniteMeasure ν]
    (h:∀f:ℂ→ᵇℝ,(∀w,0≤f w)→(∫w,f w∂μ)≤∫w,f w∂ν):μ≤ν:=by
  have hC:∀C:Set ℂ,IsCompact C→μ C≤ν C:=by
    intro C hC
    rw [Set.measure_eq_iInf_isOpen C ν]
    apply le_iInf
    intro U
    apply le_iInf
    intro hCU
    apply le_iInf
    intro hU
    have hDis:Disjoint Uᶜ C:=by
      apply Set.disjoint_left.mpr
      exact fun w hW hC=>hW (hCU hC)
    obtain ⟨f,hZero,hOne,hRange⟩:=exists_bounded_zero_one_of_closed
      hU.isClosed_compl hC.isClosed hDis
    have hf0:∀w,0≤f w:=fun w=>(hRange w).1
    have hIntμ:Integrable f μ:=Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun w=>f.norm_coe_le_norm w)
    have hIntν:Integrable f ν:=Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun w=>f.norm_coe_le_norm w)
    have hLow:μ.real C≤∫w,f w∂μ:=by
      rw [←integral_indicator_one hC.isClosed.measurableSet]
      apply integral_mono_ae ((integrable_const (1:ℝ)).indicator hC.isClosed.measurableSet) hIntμ
      apply ae_of_all
      intro w
      by_cases hw:w∈C
      · simp [Set.indicator_of_mem hw,hOne hw]
      · simp [Set.indicator_of_notMem hw,hf0 w]
    have hHigh:(∫w,f w∂ν)≤ν.real U:=by
      rw [←integral_indicator_one hU.measurableSet]
      apply integral_mono_ae hIntν ((integrable_const (1:ℝ)).indicator hU.measurableSet)
      apply ae_of_all
      intro w
      by_cases hw:w∈U
      · simp [Set.indicator_of_mem hw,(hRange w).2]
      · simp [Set.indicator_of_notMem hw,hZero hw]
    have H:μ.real C≤ν.real U:=hLow.trans ((h f hf0).trans hHigh)
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ C),←ENNReal.ofReal_toReal (measure_ne_top ν U)]
    exact ENNReal.ofReal_le_ofReal H
  apply Measure.le_iff.mpr
  intro E hE
  rw [hE.measure_eq_iSup_isCompact μ]
  exact iSup_le fun C=>iSup_le fun hCE=>iSup_le fun hComp=>(hC C hComp).trans (measure_mono hCE)

theorem jw_weak_restricted_measure_order {A B G:Set ℂ}
    (hA:IsClosed A)(hB:IsClosed B)(hG:IsClosed G)
    (hAG:Disjoint A G)(hBG:Disjoint B G)
    (μ ν:ℕ→Measure ℂ)(μLim νLim:Measure ℂ)
    [IsFiniteMeasure μLim][IsFiniteMeasure νLim]
    (hμFin:∀j,IsFiniteMeasure (μ j))(hνFin:∀j,IsFiniteMeasure (ν j))
    (hμSupp:∀ᶠj in atTop,μ j (A∪G)ᶜ=0)(hνSupp:∀ᶠj in atTop,ν j (B∪G)ᶜ=0)
    (hμLim:μLim (A∪G)ᶜ=0)(hνLim:νLim (B∪G)ᶜ=0)
    (hμW:∀f:ℂ→ᵇℝ,Tendsto (fun j=>∫w,f w∂μ j) atTop (𝓝 (∫w,f w∂μLim)))
    (hνW:∀f:ℂ→ᵇℝ,Tendsto (fun j=>∫w,f w∂ν j) atTop (𝓝 (∫w,f w∂νLim)))
    (hComp:∀ᶠj in atTop,(μ j).restrict G≤(ν j).restrict G):
    μLim.restrict G≤νLim.restrict G:=
  jw_measure_order_of_nonnegative_tests _ _ (jw_weak_restricted_test_order hA hB hG hAG hBG
    μ ν μLim νLim hμFin hνFin hμSupp hνSupp hμLim hνLim hμW hνW hComp)

end Caloric.Actual
