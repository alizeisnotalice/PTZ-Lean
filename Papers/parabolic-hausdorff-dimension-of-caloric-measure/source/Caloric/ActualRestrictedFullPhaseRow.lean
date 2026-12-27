import Caloric.ActualRestrictedStaticPhaseRow
import Caloric.ActualFullPhaseRow

/-! True full phase row of the selected compact carrier. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset Metric

def restrictedFullGroupUnitAction {E:Type*}[Fintype E](Ω:Set (SpaceTime 1))(U:Set (Spatial 1))
    (opened:Set ℝ)(κ:E→Kernel ℝ (Spatial 1))(g:ℝ→ℝ≥0∞):ℝ≥0∞ :=
  ∑e,∫⁻z,∫⁻p,fullGroupHitTest Ω U z.1 z.2 g p∂wienerMeasure 1∂fullUnitInput opened (κ e)

theorem actual_restricted_full_to_unit_phase_action {E:Type*}[Fintype E](Ω:Set (SpaceTime 1))(U:Set (Spatial 1))
    (opened:Set ℝ)(hOpen:MeasurableSet opened)(κ:E→ Kernel ℝ (Spatial 1))
    [∀e,IsMarkovKernel (κ e)](a:ℝ)(v:ℝ≥0)
    (g:ℝ→ℝ≥0∞)(hSupp:∀t,t∉Ioc a (a+(v:ℝ))→ g t=0)
    (hClosed:Disjoint (Icc a (a+(v:ℝ))) opened):
    restrictedFullGroupUnitAction Ω U opened κ g≤restrictedUnitPhaseRowAction Ω U a v opened κ (fun r=>g (a+r)) := by
  classical
  unfold restrictedFullGroupUnitAction restrictedUnitPhaseRowAction
  apply sum_le_sum
  intro e he
  let B: Set UnitInputState:=Prod.fst ⁻¹' Iio a
  have hB:MeasurableSet B:=measurable_fst measurableSet_Iio
  let F (z:UnitInputState):=∫⁻p,phaseGroupHitTest Ω U z.1 z.2 (a-z.1).toNNReal v (fun r=>g (a+r)) p∂wienerMeasure 1
  have hP:∀ᵐz∂fullUnitInput opened (κ e),
      (∫⁻p,fullGroupHitTest Ω U z.1 z.2 g p∂wienerMeasure 1)≤B.indicator F z := by
    filter_upwards [fullUnitInput_open_AE opened hOpen (κ e)] with z hz
    have hh(p:SpatialPath 1):fullGroupHitTest Ω U z.1 z.2 g p≤
        if z.1<a then phaseGroupHitTest Ω U z.1 z.2 (a-z.1).toNNReal v (fun r=>g (a+r)) p else 0 :=
      fullGroupHitTest_closed_cell_le Ω U opened z.2 p g hz hClosed hSupp
    by_cases hs:z∈B
    · rw [indicator_of_mem hs];unfold F
      apply lintegral_mono
      have hs':z.1<a:=hs
      intro p;simpa only [if_pos hs'] using hh p
    · rw [indicator_of_notMem hs]
      have hs':¬z.1<a:=hs
      apply (lintegral_mono (fun p=>by simpa only [if_neg hs'] using hh p)).trans
      rw [lintegral_zero]
  apply (lintegral_mono_ae hP).trans_eq
  rw [lintegral_indicator hB,fullUnitInput_restrict_past opened hOpen (κ e) a]

theorem actual_restricted_full_unit_phase_row_bound {k:ℕ}{E:Type*}[Fintype E]{ρ L:ℝ}(G:ActualRestrictedGroups k ρ E)(hk:0<k)
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hL:1≤L)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hΩc:Ωᶜ.Nonempty)
    (a:ℝ){v:ℝ≥0}(hv:v≤1)(opened:Set ℝ)(hOpen:MeasurableSet opened)
    (κ:E→Kernel ℝ (Spatial 1))[∀e,IsMarkovKernel (κ e)]
    (e:E){g:ℝ→ℝ≥0∞}(hg:Measurable g)
    (hSupp:∀t,t∉Ioc a (a+(v:ℝ))→g t=0)
    (hClosed:Disjoint (Icc a (a+(v:ℝ))) opened)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,(y,timeMake (a+(t:ℝ)))∉Ω↔y∈G.carrier)
    (hSource:∀ᵐy∂volume,restrictedTotalUnitSurvivorDensity a opened κ hΩ y≤ENNReal.ofReal
      (2^48*L^2*(1+infDist y (G.carrier))^(3/4:ℝ))):
    restrictedFullGroupUnitAction Ω (G.group e) opened κ g≤
      ∫⁻t,ENNReal.ofReal (2^59*L^2*(t-a)^(-9/16:ℝ))*g t := by
  apply (actual_restricted_full_to_unit_phase_action Ω _ opened hOpen κ a v g hSupp hClosed).trans
  have hRel:∀r,r∉Ioc (0:ℝ) (v:ℝ)→g (a+r)=0 := by
    intro r hr;apply hSupp;intro ht;apply hr
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  apply (actual_restricted_unit_phase_row_bound G hk hρ hSmall hL hΩ hΩc a hv opened hOpen κ e
    (hg.comp (measurable_const.add measurable_id)) hRel hPhase hSource).trans_eq
  exact translated_phase_test_integral a L g hg

end Caloric.Actual
