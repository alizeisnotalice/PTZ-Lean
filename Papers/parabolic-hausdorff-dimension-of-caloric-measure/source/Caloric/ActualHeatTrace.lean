import Caloric.ActualHeatWindow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! True time-dependent heat test trace at the origin and an exact
smooth positive-time cutoff. No heat-boundary distribution assumed.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Metric Real Filter MeasureTheory

def actualHeatTrace {n : ℕ} (q : Spatial n×ℝ→ℝ) (t : ℝ≥0) :=
  ∫ p : SpatialPath n,q (√(2:ℝ) • p t,(t:ℝ)) ∂wienerMeasure n

theorem actualHeatTrace_continuous {n : ℕ} {q : Spatial n×ℝ→ℝ}
    (hq : Continuous q) (hqc : HasCompactSupport q) :
    Continuous (actualHeatTrace q) := by
  obtain ⟨M,hM⟩ := hqc.exists_bound_of_continuous hq
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold actualHeatTrace
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>max M 0)
  · exact Eventually.of_forall (fun u=>
      (by
        have hm : Measurable (fun p : SpatialPath n=>(√(2:ℝ) • p u,(u:ℝ))) := by
          have hm : Measurable (fun p : SpatialPath n=>√(2:ℝ) • p u) := by
            simpa [physicalPos] using physicalPos_variable_measurable (0:Spatial n) (measurable_const : Measurable (fun _ : SpatialPath n=>u))
          exact hm.prodMk measurable_const
        exact (hq.measurable.comp hm).aestronglyMeasurable))
  · exact Eventually.of_forall (fun u=>ae_of_all _ (fun p=>(hM _).trans (le_max_left _ _)))
  · exact integrable_const _
  · exact ae_of_all _ (fun p=>by
      have hs : Continuous (fun u : ℝ≥0=>√(2:ℝ) • p u) := by fun_prop
      have h : Continuous (fun u : ℝ≥0=>q (√(2:ℝ) • p u,(u:ℝ))) :=
        hq.comp (hs.prodMk continuous_subtype_val)
      exact h.continuousAt.tendsto)

theorem actualHeatTrace_zero {n : ℕ} (q : Spatial n×ℝ→ℝ) :
    actualHeatTrace q 0=q (0,0) := by
  unfold actualHeatTrace
  have h : (fun p : SpatialPath n=>q (√(2:ℝ) • p 0,(0:ℝ)))=ᵐ[wienerMeasure n]
      (fun _=>q (0,0)) := by
    filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
    simp [hp]
  change (∫ p : SpatialPath n,q (√(2:ℝ) • p 0,(0:ℝ)) ∂wienerMeasure n)=_
  rw [integral_congr_ae h]
  simp

theorem actualHeatTrace_eq_integral {n : ℕ} (q : Spatial n×ℝ→ℝ)
    (hq : Measurable q) {t : ℝ≥0} (ht : 0<t) :
    actualHeatTrace q t=∫ x : Spatial n,heatKernel x (t:ℝ)*q (x,(t:ℝ)) := by
  let f (x : Spatial n) := q (x,(t:ℝ))
  let g (p : SpatialPath n) := √(2:ℝ) • p t
  have hf : Measurable f := hq.comp (measurable_id.prodMk measurable_const)
  have hg : Measurable g := by
    simpa [g,physicalPos] using physicalPos_variable_measurable (0:Spatial n) (measurable_const : Measurable (fun _ : SpatialPath n=>t))
  have h := freePosition_heatLaw (wienerLaw_actual n) (0:Spatial n) ht
  have he : Measure.map g (wienerMeasure n)=(volume : Measure (Spatial n)).withDensity
      (fun x=>ENNReal.ofReal (heatKernel x (t:ℝ))) := by
    simpa [g] using h
  unfold actualHeatTrace
  change (∫ p,f (g p) ∂wienerMeasure n)=_
  rw [←integral_map hg.aemeasurable hf.aestronglyMeasurable,he,
    integral_withDensity_eq_integral_toReal_smul]
  · congr 1
    funext x
    rw [ENNReal.toReal_ofReal (heatKernel_nonneg _ _),smul_eq_mul] <;> rfl
  · exact ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp (measurable_id.prodMk measurable_const))
  · exact ae_of_all _ fun _=>ENNReal.ofReal_lt_top

def positiveTimeCut (ε : ℝ) (t : ℝ) :=
  Real.smoothTransition ((t-ε)/ε)

theorem positiveTimeCut_contDiff {ε : ℝ} : ContDiff ℝ (↑(⊤:ℕ∞)) (positiveTimeCut ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem positiveTimeCut_zero {ε t : ℝ} (hε : 0<ε) (ht : t≤ε) :
    positiveTimeCut ε t=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hε.le)

theorem positiveTimeCut_one {ε t : ℝ} (hε : 0<ε) (ht : 2*ε≤t) :
    positiveTimeCut ε t=1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by linarith))

theorem positiveTimeCut_range (ε t : ℝ) :
    0≤positiveTimeCut ε t ∧ positiveTimeCut ε t≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem positiveTimeCut_monotone {ε : ℝ} (hε : 0<ε) :
    Monotone (positiveTimeCut ε) := by
  intro t u htu
  exact Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right htu _) hε.le)

theorem positiveTimeCut_deriv_nonneg {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    0≤deriv (positiveTimeCut ε) t :=
  (positiveTimeCut_monotone hε).deriv_nonneg

theorem positiveTimeCut_deriv_off {ε t : ℝ} (hε : 0<ε) (ht : t∉Icc ε (2*ε)) :
    deriv (positiveTimeCut ε) t=0 := by
  have H : t<ε∨2*ε<t := by
    by_contra! h
    exact ht ⟨h.1,h.2⟩
  rcases H with h|h
  · have he : positiveTimeCut ε=ᶠ[𝓝 t](fun _=>0) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact positiveTimeCut_zero hε (le_of_lt (show u<ε from hu))
    exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he).deriv
  · have he : positiveTimeCut ε=ᶠ[𝓝 t](fun _=>1) := by
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact positiveTimeCut_one hε (le_of_lt (show 2*ε<u from hu))
    exact ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq he).deriv

theorem positiveTimeCut_deriv_compact {ε : ℝ} (hε : 0<ε) :
    HasCompactSupport (deriv (positiveTimeCut ε)) := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro t ht
  by_contra h
  exact ht (positiveTimeCut_deriv_off hε h)

theorem positiveTimeCut_deriv_integral_one {ε : ℝ} (hε : 0<ε) :
    (∫ t,deriv (positiveTimeCut ε) t)=1 := by
  have hc : ContDiff ℝ 1 (positiveTimeCut ε) := positiveTimeCut_contDiff.of_le (by norm_num)
  have hderiv : Continuous (deriv (positiveTimeCut ε)) := hc.continuous_deriv (by norm_num)
  have hi : Integrable (deriv (positiveTimeCut ε)) :=
    hderiv.integrable_of_hasCompactSupport (positiveTimeCut_deriv_compact hε)
  have he : (∫ t,deriv (positiveTimeCut ε) t)=
      ∫ t in Icc ε (2*ε),deriv (positiveTimeCut ε) t := by
    rw [←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact ae_of_all _ (fun t=>by by_cases ht:t∈Icc ε (2*ε) <;> simp [ht,positiveTimeCut_deriv_off hε])
  rw [he,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _=>hc.differentiable (by norm_num) t)
    (hderiv.intervalIntegrable _ _),positiveTimeCut_one hε le_rfl,positiveTimeCut_zero hε le_rfl,sub_zero]

end Caloric.Actual
