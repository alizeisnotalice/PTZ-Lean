import Caloric.ActualFreeReturnTail

/-! Exact near-anchor return probability, isolated from the
large stopped-frame assembly. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

theorem actual_pointReturn_one_tail_half (x:Spatial 1)(z:SpaceTime 1)
    (hx: |z.1 0-x 0|≤1/2):
    wienerMeasure 1 {p|(1:ℝ≥0∞)≤pointReturnTime x z p}≤(1/2:ℝ≥0∞):=by
  have hT:=actual_pointReturn_tail_bound x z (t:=1) (by norm_num)
  simp only [ENNReal.coe_one,NNReal.coe_one,sqrt_one,mul_one] at hT
  refine hT.trans ?_
  have hπ:1≤√π:=by
    have h:=sqrt_le_sqrt (show (1:ℝ)≤π by linarith [pi_gt_three])
    simpa only [sqrt_one] using h
  have hReal:|z.1 0-x 0|/√π≤(1/2:ℝ):=
    (div_le_iff₀ (sqrt_pos.2 pi_pos)).2 (by linarith)
  have h:=ENNReal.ofReal_le_ofReal hReal
  norm_num only [ENNReal.ofReal_div_of_pos,ENNReal.ofReal_one] at h
  exact h

theorem actual_pointReturn_half_before_one (x:Spatial 1)(z:SpaceTime 1)
    (hx: |z.1 0-x 0|≤1/2):
    (1/2:ℝ≥0∞)≤wienerMeasure 1 {p|pointReturnTime x z p<(1:ℝ≥0∞)}:=by
  let D:Set (SpatialPath 1):={p|(1:ℝ≥0∞)≤pointReturnTime x z p}
  have hτ:Measurable (pointReturnTime x z):=exitTime_measurable (c:=.forward) (pointReturnDomain_open x) z
  have hD:MeasurableSet D:=measurableSet_le measurable_const hτ
  have hTail:wienerMeasure 1 D≤(1/2:ℝ≥0∞):=actual_pointReturn_one_tail_half x z hx
  have he:{p|pointReturnTime x z p<(1:ℝ≥0∞)}=Dᶜ:=by ext p;simp [D,not_le]
  rw [he,measure_compl hD (measure_ne_top _ _),measure_univ]
  have h:=tsub_le_tsub_left hTail (1:ℝ≥0∞)
  have hNum:(1:ℝ≥0∞)-1/2=1/2:=by norm_num
  rw [hNum] at h
  exact h

theorem actual_pointReturn_one_tail_lt_three_quarters (x:Spatial 1)(z:SpaceTime 1)
    (hx: |z.1 0-x 0|≤1):
    wienerMeasure 1 {p|(1:ℝ≥0∞)≤pointReturnTime x z p}<(3/4:ℝ≥0∞):=by
  have hT:=actual_pointReturn_tail_bound x z (t:=1) (by norm_num)
  simp only [ENNReal.coe_one,NNReal.coe_one,sqrt_one,mul_one] at hT
  refine hT.trans_lt ?_
  have hπ:(4/3:ℝ)<√π:=by
    have hSq:(4/3:ℝ)^2<π:=by linarith [pi_gt_three]
    have h:=sqrt_lt_sqrt (by positivity:(0:ℝ)≤(4/3)^2) hSq
    rwa [sqrt_sq (by norm_num:0≤(4/3:ℝ))] at h
  have hReal:|z.1 0-x 0|/√π<(3/4:ℝ):=
    (div_lt_iff₀ (sqrt_pos.2 pi_pos)).2 (by linarith)
  have hOF:ENNReal.ofReal (|z.1 0-x 0|/√π)<ENNReal.ofReal (3/4:ℝ):=
    ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(3/4:ℝ)) |>.2 hReal
  simpa [ENNReal.ofReal_div_of_pos] using hOF

theorem actual_pointReturn_quarter_before_one (x:Spatial 1)(z:SpaceTime 1)
    (hx: |z.1 0-x 0|≤1):
    (1/4:ℝ≥0∞)<wienerMeasure 1 {p|pointReturnTime x z p<(1:ℝ≥0∞)}:=by
  let D:Set (SpatialPath 1):={p|(1:ℝ≥0∞)≤pointReturnTime x z p}
  have hτ:Measurable (pointReturnTime x z):=exitTime_measurable (c:=.forward) (pointReturnDomain_open x) z
  have hD:MeasurableSet D:=measurableSet_le measurable_const hτ
  have hTail:wienerMeasure 1 D<(3/4:ℝ≥0∞):=actual_pointReturn_one_tail_lt_three_quarters x z hx
  have he:{p|pointReturnTime x z p<(1:ℝ≥0∞)}=Dᶜ:=by ext p;simp [D,not_le]
  rw [he,measure_compl hD (measure_ne_top _ _),measure_univ]
  have hLt:(3/4:ℝ≥0∞)<1:=by
    apply (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top).1
    norm_num [ENNReal.toReal_div]
  have hFin:wienerMeasure 1 D≠⊤:=measure_ne_top _ _
  have hTailR: (wienerMeasure 1 D).toReal<(3/4:ℝ):=by
    have h: (wienerMeasure 1 D).toReal < ((3/4:ℝ≥0∞)).toReal :=
      (ENNReal.toReal_lt_toReal hFin (by finiteness)).2 hTail
    simpa using h
  have hSubFin:(1:ℝ≥0∞)-wienerMeasure 1 D≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  apply (ENNReal.toReal_lt_toReal (by norm_num) hSubFin).1
  rw [ENNReal.toReal_sub_of_le (hTail.le.trans hLt.le) ENNReal.one_ne_top]
  norm_num <;> linarith

end Caloric.Actual
