import Caloric.ActualCoordinateLiftHit
import Caloric.ActualSourceGauge

/-! Exact product Frostman gauge and exhaustion. Each retained
reference measure has its own finite Frostman coefficient;
no uniform bound across the exhausted pieces is presumed.
Source-only until compilation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1600000

theorem actualCoordinateProject_dist_le {n:ℕ}(i:Fin (n+1))(z w:SpaceTime (n+1)):
    dist (actualCoordinateProject i z) (actualCoordinateProject i w)≤dist z w:=by
  rw [parabolic_dist,parabolic_dist]
  apply max_le_max _ (le_refl _)
  have hNorm:‖renewalScalarPoint (z.1 i)-renewalScalarPoint (w.1 i)‖=|z.1 i-w.1 i|:=by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_one,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs,renewalScalarPoint]
  change ‖renewalScalarPoint (z.1 i)-renewalScalarPoint (w.1 i)‖≤‖z.1-w.1‖
  rw [hNorm]
  exact PiLp.norm_apply_le (z.1-w.1) i

def actualTransverseBox {n:ℕ}(x:Spatial n)(r:ℝ):Set (Spatial n):=
  WithLp.ofLp ⁻¹' Set.pi univ (fun j=>Ioo (x j-r) (x j+r))

theorem actualTransverseBox_measurable {n:ℕ}(x:Spatial n)(r:ℝ):
    MeasurableSet (actualTransverseBox x r):=
  (PiLp.continuous_ofLp 2 _).measurable (MeasurableSet.univ_pi fun _=>measurableSet_Ioo)

theorem actualTransverseBox_volume {n:ℕ}(x:Spatial n){r:ℝ}(hr:0≤r):
    (volume:Measure (Spatial n)) (actualTransverseBox x r)=(ENNReal.ofReal (2*r))^n:=by
  unfold actualTransverseBox
  rw [←Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable (MeasurableSet.univ_pi fun _=>measurableSet_Ioo),
    (PiLp.volume_preserving_ofLp (Fin n)).map_eq,volume_pi,Measure.pi_pi]
  simp only [Real.volume_Ioo]
  simp_rw [show ∀j:Fin n,x j+r-(x j-r)=2*r by intro j;ring]
  simp

theorem actualCoordinateMerge_ball_subset {n:ℕ}(i:Fin (n+1))(z:SpaceTime (n+1)){r:ℝ}:
    actualCoordinateMerge i ⁻¹' ball z r⊆
      ball (actualCoordinateProject i z) r×ˢactualTransverseBox (actualCoordinateDrop i z.1) r:=by
  intro w hw
  have hdist:dist (actualCoordinateMerge i w) z<r:=hw
  constructor
  · change dist w.1 (actualCoordinateProject i z)<r
    rw [←actualCoordinateProject_merge i w]
    exact (actualCoordinateProject_dist_le i _ _).trans_lt hdist
  · change ∀j:Fin n,j∈univ→w.2 j∈Ioo ((z.1 (i.succAbove j))-r) ((z.1 (i.succAbove j))+r)
    intro j _
    rw [parabolic_dist] at hdist
    have hA:|w.2 j-z.1 (i.succAbove j)|≤‖(actualCoordinateMerge i w).1-z.1‖:=by
      have h:=PiLp.norm_apply_le ((actualCoordinateMerge i w).1-z.1) (i.succAbove j)
      change ‖Fin.insertNth (α:=fun _=>ℝ) i (w.1.1 0) (fun k=>w.2 k) (i.succAbove j)-z.1 (i.succAbove j)‖≤_ at h
      rw [Fin.insertNth_apply_succAbove,Real.norm_eq_abs] at h
      exact h
    have hb:=hA.trans_lt ((max_lt_iff.mp hdist).1)
    rw [abs_lt] at hb
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩

theorem actualCoordinateLift_ball_le {n:ℕ}(i:Fin (n+1))(ν:Measure (SpaceTime 1))
    (z:SpaceTime (n+1)){r:ℝ}(hr:0<r):
    actualCoordinateLiftMeasure i ν (ball z r)≤
      ν (ball (actualCoordinateProject i z) r)*(ENNReal.ofReal (2*r))^n:=by
  unfold actualCoordinateLiftMeasure
  rw [Measure.map_apply (actualCoordinateMerge_continuous i).measurable measurableSet_ball]
  refine (measure_mono (actualCoordinateMerge_ball_subset i z)).trans_eq ?_
  rw [Measure.prod_prod,actualTransverseBox_volume _ hr.le]

theorem sourceGaugeReal_product {s A r:ℝ}(n:ℕ)(hr:0<r):
    sourceGaugeReal s A r*r^n=sourceGaugeReal (s+n) A r:=by
  unfold sourceGaugeReal
  rw [rpow_add hr,Real.rpow_natCast]
  ring

theorem actualCoordinateLift_gauge_ac {n:ℕ}(i:Fin (n+1))(ν:Measure (SpaceTime 1))
    {s A C δ:ℝ}(hs:0<s)(hA:0≤A)(hC:0<C)(hδ:0<δ)
    (hBall:∀x:SpaceTime 1,∀r:ℝ,0 < r → r < δ → ν (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r)):
    actualCoordinateLiftMeasure i ν≪sourceGaugeHausdorff (s+n) A:=by
  apply actualSourceGauge_ball_ac _ (s:=s+n) (A:=A) (C:=C*2^n) (δ:=min δ 1)
    (by positivity) hA (by positivity) (lt_min hδ one_pos)
  intro z r hr hR
  have hrδ:r<δ:=hR.trans_le (min_le_left _ _)
  have hr1:r≤1:=hR.le.trans (min_le_right _ _)
  refine (actualCoordinateLift_ball_le i ν z hr).trans ((mul_le_mul_left (hBall _ r hr hrδ) _).trans_eq ?_)
  rw [←ENNReal.ofReal_pow (by positivity:0≤2*r),
    ←ENNReal.ofReal_mul (mul_nonneg hC.le (sourceGaugeReal_nonneg s A hr hr1)),mul_pow]
  congr 1
  calc
    _=(C*2^n)*(sourceGaugeReal s A r*r^n):=by ring
    _=_:=by rw [sourceGaugeReal_product n hr]

/-- Exhaustion by countably many retained Frostman pieces,
not an unsupported product of general Hausdorff-AC measures. -/
theorem actualCoordinateLift_exhausted_gauge_ac {n:ℕ}(i:Fin (n+1))
    (ν:Measure (SpaceTime 1))(σ:ℕ→Measure (SpaceTime 1))
    (hν:ν≪Measure.sum σ){s A:ℝ}(hs:0<s)(hA:0≤A)
    (hσ:∀N,∃C δ:ℝ,0<C∧0<δ∧∀x:SpaceTime 1,∀r:ℝ,0 < r → r < δ → 
      σ N (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r)):
    actualCoordinateLiftMeasure i ν≪sourceGaugeHausdorff (s+n) A:=by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hNull
  unfold actualCoordinateLiftMeasure
  rw [Measure.map_apply (actualCoordinateMerge_continuous i).measurable hE]
  apply hν.prod (Measure.AbsolutelyContinuous.rfl) 
  rw [Measure.prod_sum_left,Measure.sum_apply _ ((actualCoordinateMerge_continuous i).measurable hE)]
  apply ENNReal.tsum_eq_zero.mpr
  intro N
  obtain ⟨C,δ,hC,hδ,hB⟩:=hσ N
  have h:=actualCoordinateLift_gauge_ac i (σ N) hs hA hC hδ hB hNull
  unfold actualCoordinateLiftMeasure at h
  rwa [Measure.map_apply (actualCoordinateMerge_continuous i).measurable hE] at h

theorem actualGauge_exhaustion_ac {Y:Type*}[MeasurableSpace Y]
    (μ:Measure Y)(σ:ℕ→Measure Y)
    (h:∀E:Set Y,MeasurableSet E→(⨆N,σ N E)=μ E):μ≪Measure.sum σ:=by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE h0
  rw [Measure.sum_apply _ hE] at h0
  rw [←h E hE,ENNReal.iSup_eq_zero]
  exact fun n=>ENNReal.tsum_eq_zero.mp h0 n

/-- A genuine exterior launch law dominated by the exhausted
one-coordinate reference automatically has the larger-dimensional
gauge-null property, with all free coordinates integrated. -/
theorem actualCoordinateLift_caloric_exhausted_gauge {n:ℕ}
    (i:Fin (n+1))(c:Clock){Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω){z:SpaceTime (n+1)}
    (hz:actualCoordinateProject i z∈Ω)
    (ν:Measure (SpaceTime 1))(σ:ℕ→Measure (SpaceTime 1))
    (hν:caloricMeasure (wienerMeasure 1) c Ω (actualCoordinateProject i z)≪ν)
    (hExh:ν≪Measure.sum σ){s A:ℝ}(hs:0<s)(hA:0≤A)
    (hσ:∀N,∃C δ:ℝ,0<C∧0<δ∧∀x:SpaceTime 1,∀r:ℝ,0 < r → r < δ → 
      σ N (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r)):
    caloricMeasure (wienerMeasure (n+1)) c (actualCoordinateProject i ⁻¹' Ω) z≪sourceGaugeHausdorff (s+n) A:=by
  exact (actualCoordinateLift_caloric_ac i c hΩ hz).trans
    (actualCoordinateLift_exhausted_gauge_ac i _ σ (hν.trans hExh) hs hA hσ)

end Caloric.Actual
