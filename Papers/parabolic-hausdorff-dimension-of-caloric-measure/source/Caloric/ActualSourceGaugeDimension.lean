import Caloric.ActualSourceGauge
import Caloric.ActualDimensions

/-! All positive parts of a genuine gauge-absolutely-continuous
measure have the manuscript's Hausdorff dimension. The critical
logarithmic gauge is compared to every strictly lower power,
not falsely to the critical Hausdorff power itself. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Function Real Metric
set_option maxHeartbeats 1200000

theorem sourceGaugeCost_small_power {s A t:ℝ}(hA:0≤A)(ht:0<t)(hts:t<s):
    sourceGaugeCost s A ≤ᶠ[𝓝[≥] (0:ℝ≥0∞)]
      ENNReal.ofReal ((2:ℝ)^A)•(fun d:ℝ≥0∞=>d^t):=by
  obtain ⟨δ,hδ,hB⟩:∃δ>0,Ioo (0:ℝ) δ⊆{r|sourceGaugeReal s A r≤2^A*r^t}:=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (sourceGaugeReal_small_power hA hts)
  filter_upwards [Ico_mem_nhdsGE (ENNReal.ofReal_pos.mpr hδ)] with d hd
  by_cases h0:d=0
  · subst d
    simp [sourceGaugeCost,ENNReal.zero_rpow_of_pos ht]
  · have hT:d≠⊤:=ne_top_of_lt (hd.2.trans_le le_top)
    let r:=d.toReal
    have hr:0<r:=ENNReal.toReal_pos h0 hT
    have hrδ:r<δ:=by
      have h:=ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hd.2
      simpa only [ENNReal.toReal_ofReal hδ.le] using h
    have he:ENNReal.ofReal r=d:=ENNReal.ofReal_toReal hT
    rw [←he,sourceGaugeCost_ofReal hr]
    change ENNReal.ofReal (sourceGaugeReal s A r)≤ENNReal.ofReal ((2:ℝ)^A)*(ENNReal.ofReal r)^t
    rw [ENNReal.ofReal_rpow_of_nonneg hr.le ht.le,←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hB ⟨hr,hrδ⟩)

theorem actualSourceGauge_power_ac {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    {s A t:ℝ}(hA:0≤A)(ht:0<t)(hts:t<s):
    (sourceGaugeHausdorff s A:Measure X)≪μH[t]:=by
  let c:=ENNReal.ofReal ((2:ℝ)^A)
  have hc:c≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hcT:c≠⊤:=ENNReal.ofReal_ne_top
  have hCmp:(sourceGaugeHausdorff s A:Measure X)≤c•μH[t]:=
    Measure.mkMetric_mono_smul hcT hc (sourceGaugeCost_small_power hA ht hts)
  intro E h0
  have h:=hCmp E
  simpa only [Measure.smul_apply,smul_eq_mul,h0,mul_zero,le_zero_iff] using h

theorem actualSourceGauge_lower_dimension {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    (μ:Measure X){s:ℝ≥0}{A:ℝ}(hA:0≤A)(hμ:μ≪sourceGaugeHausdorff (s:ℝ) A):
    (s:ℝ≥0∞)≤lowerMeasureDim μ:=by
  by_contra! h
  obtain ⟨t,ht₁,ht₂⟩:=exists_between h
  have htT:t≠⊤:=ne_top_of_lt ht₂
  let u:=t.toNNReal
  have hu:(u:ℝ≥0∞)=t:=ENNReal.coe_toNNReal htT
  have hu0:0<(u:ℝ):=by
    have h0:(0:ℝ≥0∞)<(u:ℝ≥0∞):=by rw [hu];exact bot_le.trans_lt ht₁
    exact_mod_cast h0
  have huS:(u:ℝ)<(s:ℝ):=by
    have hlt:(u:ℝ≥0∞)<(s:ℝ≥0∞):=by rw [hu];exact ht₂
    exact_mod_cast hlt
  have hDim:=lowerDim_of_AC_hausdorff (hμ.trans (actualSourceGauge_power_ac hA hu0 huS))
  rw [hu] at hDim
  exact ht₁.not_ge hDim

end Caloric.Actual
