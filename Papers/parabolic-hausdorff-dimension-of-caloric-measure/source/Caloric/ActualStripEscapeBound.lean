import Caloric.ActualRayEarlyBound
import Caloric.ActualCoordinateLiftHit

/-! True spatial strip escape bound. All times, both clocks,
arbitrary active coordinate. Uses continuity and genuine point
Laplace law, and no optional-stopping inequality premise.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1400000

def actualScalarCenteredStrip (m b:ℝ):Set (SpaceTime 1):=
  {y | |y.1 0-m|<b}

theorem actualScalarCenteredStrip_open (m b:ℝ):IsOpen (actualScalarCenteredStrip m b):=
  isOpen_lt (((PiLp.continuous_apply 2 (fun _:Fin 1=>ℝ) 0).comp continuous_fst).sub continuous_const).abs continuous_const

theorem actualScalarStrip_hit_le_two_points (c:Clock)(z:SpaceTime 1){b:ℝ}(hb:0<b)
    (p:SpatialPath 1)(hp:p 0=0){t:ℝ≥0}
    (h:exitTime c (actualScalarCenteredStrip (z.1 0) b) z p≤(t:ℝ≥0∞)):
    pointReturnTime (renewalScalarPoint (z.1 0-b)) z p≤(t:ℝ≥0∞)∨
      pointReturnTime (renewalScalarPoint (z.1 0+b)) z p≤(t:ℝ≥0∞):=by
  let U:=actualScalarCenteredStrip (z.1 0) b
  have hU:=actualScalarCenteredStrip_open (z.1 0) b
  obtain ⟨v,hv,hHit⟩:∃v≤t,v∈hitTimes c U z p:=(exitTime_le_iff_hit hU z p t).mp h
  let F(u:ℝ≥0):ℝ:=(trajectory c z p u).1 0
  have hF:Continuous F:=(PiLp.continuous_apply 2 (fun _:Fin 1=>ℝ) 0).comp (continuous_trajectory c z p).fst
  have hInit:F 0=z.1 0:=by change (trajectory c z p 0).1 0=z.1 0;rw [trajectory_zero _ _ _ hp]
  have hGap:b≤|F v-z.1 0|:=le_of_not_gt hHit
  by_cases hSide:F v≤z.1 0
  · rw [abs_of_nonpos (sub_nonpos.mpr hSide)] at hGap
    have hBetween:z.1 0-b∈Icc (F v) (F 0):=⟨by linarith,by rw [hInit];linarith⟩
    obtain ⟨u,hu,hEq⟩:=intermediate_value_Icc' (show 0≤v from zero_le) hF.continuousOn hBetween
    have hx:(trajectory c z p u).1=renewalScalarPoint (z.1 0-b):=by
      rw [←renewalScalarPoint_coord_inverse ((trajectory c z p u).1)]
      exact congrArg renewalScalarPoint hEq
    left
    rw [←pointReturnTime_clock c]
    exact (exitTime_le_iff_hit (pointReturnDomain_open _) z p t).2
      ⟨u,hu.2.trans hv,by simpa [hitTimes,pointReturnDomain] using hx⟩
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hSide))] at hGap
    have hBetween:z.1 0+b∈Icc (F 0) (F v):=⟨by rw [hInit];linarith,by linarith⟩
    obtain ⟨u,hu,hEq⟩:=intermediate_value_Icc (show 0≤v from zero_le) hF.continuousOn hBetween
    have hx:(trajectory c z p u).1=renewalScalarPoint (z.1 0+b):=by
      rw [←renewalScalarPoint_coord_inverse ((trajectory c z p u).1)]
      exact congrArg renewalScalarPoint hEq
    right
    rw [←pointReturnTime_clock c]
    exact (exitTime_le_iff_hit (pointReturnDomain_open _) z p t).2
      ⟨u,hu.2.trans hv,by simpa [hitTimes,pointReturnDomain] using hx⟩

theorem actualScalarCenteredStrip_escape (c:Clock)(z:SpaceTime 1){b:ℝ}(hb:0<b){t:ℝ≥0}(ht:0<t):
    wienerMeasure 1 {p|exitTime c (actualScalarCenteredStrip (z.1 0) b) z p≤(t:ℝ≥0∞)}≤
      2*ENNReal.ofReal (exp (-(b^2)/(4*(t:ℝ)))):=by
  let A:={p:SpatialPath 1|pointReturnTime (renewalScalarPoint (z.1 0-b)) z p≤(t:ℝ≥0∞)}
  let B:={p:SpatialPath 1|pointReturnTime (renewalScalarPoint (z.1 0+b)) z p≤(t:ℝ≥0∞)}
  have hA:|z.1 0-(renewalScalarPoint (z.1 0-b)) 0|=b:=by rw [renewalScalarPoint_coordinate,show z.1 0-(z.1 0-b)=b by ring,abs_of_pos hb]
  have hB:|z.1 0-(renewalScalarPoint (z.1 0+b)) 0|=b:=by rw [renewalScalarPoint_coordinate,show z.1 0-(z.1 0+b)= -b by ring,abs_neg,abs_of_pos hb]
  refine (measure_mono_ae (μ:=wienerMeasure 1) (t:=A∪B) ?_).trans ((measure_union_le A B).trans ?_)
  · filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp hHit
    exact actualScalarStrip_hit_le_two_points c z hb p hp hHit
  · have h1:=actualPointEarly_distance (a:=renewalScalarPoint (z.1 0-b)) (z:=z) ht (hA.symm ▸ hb)
    have h2:=actualPointEarly_distance (a:=renewalScalarPoint (z.1 0+b)) (z:=z) ht (hB.symm ▸ hb)
    rw [hA] at h1
    rw [hB] at h2
    simpa [two_mul] using add_le_add h1 h2

theorem actualCoordinateCenteredStrip_escape {n:ℕ}(i:Fin (n+1))(c:Clock)(z:SpaceTime (n+1))
    {b:ℝ}(hb:0<b){t:ℝ≥0}(ht:0<t):
    wienerMeasure (n+1) {p|exitTime c {y| |y.1 i-z.1 i|<b} z p≤(t:ℝ≥0∞)}≤
      2*ENNReal.ofReal (exp (-(b^2)/(4*(t:ℝ)))):=by
  let U:=actualScalarCenteredStrip (z.1 i) b
  have hU:IsOpen U:=actualScalarCenteredStrip_open _ _
  have he:{y:SpaceTime (n+1)| |y.1 i-z.1 i|<b}=actualCoordinateProject i ⁻¹' U:=rfl
  rw [he,actualCoordinate_hitBy_eq i c hU z t]
  exact actualScalarCenteredStrip_escape c (actualCoordinateProject i z) hb ht

/-- Literal source strip scales: fourteen scaled units and a
midpoint half-width. Stronger than the required 2^-15 escape
bound; uniform in W>0. -/
theorem actualSourceStrip_escape_small {n:ℕ}(i:Fin (n+1))(c:Clock)(z:SpaceTime (n+1))
    (W:ℝ≥0)(hW:0<W):
    wienerMeasure (n+1) {p|exitTime c {y| |y.1 i-z.1 i|<(W:ℝ)/2} z p
      ≤((14*(W/4096)^2:ℝ≥0):ℝ≥0∞)}<(1/32768:ℝ≥0∞):=by
  let t:ℝ≥0:=14*(W/4096)^2
  have ht:0<t:=by unfold t;positivity
  have hb:0<(W:ℝ)/2:=by positivity
  have h:=actualCoordinateCenteredStrip_escape i c z hb ht
  refine h.trans_lt ?_
  have he:-( ((W:ℝ)/2)^2)/(4*(t:ℝ))≤ -32:=by
    have hW0:(W:ℝ)≠0:=by exact_mod_cast hW.ne'
    unfold t
    simp only [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat]
    field_simp [hW0] <;> norm_num
  have hE:=ENNReal.ofReal_le_ofReal (exp_le_exp.mpr he)
  have h2:2*ENNReal.ofReal (exp (-32))<2*(1/65536:ℝ≥0∞):=
    by simpa only [mul_comm] using ENNReal.mul_lt_mul_left (a:=2) (by norm_num) (by norm_num) actual_lower_exp_small
  have hEq:2*(1/65536:ℝ≥0∞)=1/32768:=by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
    simp only [ENNReal.toReal_mul,ENNReal.toReal_div]
    norm_num
  exact (mul_le_mul_right hE 2).trans_lt (h2.trans_eq hEq)

end Caloric.Actual
