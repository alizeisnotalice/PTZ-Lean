import Caloric.ActualPlanarPoissonMeasure

/-! Exact inner-circle hitting probability in a planar annulus, for
the true first exit law. No point-polar or recurrence premise.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Complex Real InnerProductSpace
set_option maxHeartbeats 1800000

def actualComplexAnnulus (r R:ℝ):Set ℂ:=ball 0 R\closedBall 0 r

theorem actualComplexAnnulus_open (r R:ℝ):IsOpen (actualComplexAnnulus r R):=
  isOpen_ball.sdiff isClosed_closedBall

theorem actualComplexAnnulus_closure_bound (r R:ℝ):
    closure (actualComplexAnnulus r R)⊆{z|r≤‖z‖ ∧ ‖z‖≤R}:=by
  apply closure_minimal
  · intro z hz
    change z∈ball (0:ℂ) R ∧ z∉closedBall (0:ℂ) r at hz
    simp only [mem_ball,mem_closedBall,dist_zero_right,not_le] at hz
    exact ⟨hz.2.le,hz.1.le⟩
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem actualComplexAnnulus_frontier_subset (r R:ℝ):
    frontier (actualComplexAnnulus r R)⊆sphere 0 r∪sphere 0 R:=by
  intro z hz
  rw [frontier,(actualComplexAnnulus_open r R).interior_eq] at hz
  have hb:=actualComplexAnnulus_closure_bound r R hz.1
  rcases eq_or_lt_of_le hb.1 with h|h
  · exact Or.inl (by simpa [mem_sphere,dist_zero_right] using h.symm)
  rcases eq_or_lt_of_le hb.2 with h'|h'
  · exact Or.inr (by simpa [mem_sphere,dist_zero_right] using h')
  · exact False.elim (hz.2 (by simp [actualComplexAnnulus,mem_ball,mem_closedBall,
      dist_zero_right,h,h']))

def actualAnnularLog (r R:ℝ)(z:ℂ):ℝ:=(Real.log R-Real.log ‖z‖)/(Real.log R-Real.log r)

theorem actualAnnularLog_harmonic {r R:ℝ}(hr:0<r)(hR:r<R):
    HarmonicOnNhd (actualAnnularLog r R) (actualComplexAnnulus r R):=by
  intro z hz
  have hN:r<‖z‖:=by
    have H:=hz.2
    simpa [mem_closedBall,dist_zero_right] using H
  have hz0:z≠0:=by
    intro h
    simp [h] at hN
    linarith
  have hLog: HarmonicAt (fun w:ℂ=>Real.log ‖w‖) z:=
    analyticAt_id.harmonicAt_log_norm hz0
  have H: HarmonicAt (fun w:ℂ=>Real.log R-Real.log ‖w‖) z:=
    (harmonicAt_const (Real.log R)).sub hLog
  have H' := H.const_smul (c:=(Real.log R-Real.log r)⁻¹)
  have he:actualAnnularLog r R=(Real.log R-Real.log r)⁻¹ • (fun w:ℂ=>Real.log R-Real.log ‖w‖):=by
    funext w
    simp only [actualAnnularLog,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [he]
  exact H' 

theorem actualAnnularLog_continuousClosure {r R:ℝ}(hr:0<r):
    ContinuousOn (actualAnnularLog r R) (closure (actualComplexAnnulus r R)):=by
  intro z hz
  have h:=actualComplexAnnulus_closure_bound r R hz
  have hN:‖z‖≠0:=ne_of_gt (hr.trans_le h.1)
  exact ((continuousAt_const.sub ((Real.continuousAt_log hN).comp continuous_norm.continuousAt)).div_const _).continuousWithinAt

theorem actual_annular_inner_hit {r R:ℝ}(hr:0<r)(hR:r<R)
    {z:ℂ}(hzr:r<‖z‖)(hzR:‖z‖<R):
    complexBrownianMeasure (actualComplexAnnulus r R) z (sphere 0 r)=
      ENNReal.ofReal (Real.log (R/‖z‖)/Real.log (R/r)):=by
  let D:=actualComplexAnnulus r R
  have hD:IsOpen D:=actualComplexAnnulus_open r R
  have hB:Bornology.IsBounded D:=isBounded_ball.subset diff_subset
  have hz:z∈D:=by simp [D,actualComplexAnnulus,mem_ball,mem_closedBall,dist_zero_right,hzr,hzR]
  let μ:=complexBrownianMeasure D z
  letI:IsProbabilityMeasure μ:=complexBrownianMeasure_probability hD hB z
  have hDen:0<Real.log R-Real.log r:=sub_pos.mpr (Real.log_lt_log hr hR)
  have hU:=actual_complex_harmonic_closed_exit hD hB
    (actualAnnularLog_harmonic hr hR) (actualAnnularLog_continuousClosure (R:=R) hr) hz
  have hFull:∀ᵐy∂μ,y∈sphere 0 r∪sphere 0 R:=
    (ae_iff.mpr (complexBrownianMeasure_frontier hD hz)).mono fun y hy=>actualComplexAnnulus_frontier_subset r R hy
  have hSame:∀ᵐy∂μ,actualAnnularLog r R y=(sphere (0:ℂ) r).indicator (fun _=> (1:ℝ)) y:=by
    filter_upwards [hFull] with y hy
    rcases hy with hy|hy
    · have hN:‖y‖=r:=by simpa [mem_sphere,dist_zero_right] using hy
      simp [actualAnnularLog,hN,Set.indicator_of_mem hy,hDen.ne']
    · have hN:‖y‖=R:=by simpa [mem_sphere,dist_zero_right] using hy
      have hNot:y∉sphere (0:ℂ) r:=by
        intro h
        have hNr:‖y‖=r:=by simpa [mem_sphere,dist_zero_right] using h
        linarith
      simp [actualAnnularLog,hN,Set.indicator_of_notMem hNot]
  change actualAnnularLog r R z=∫y,actualAnnularLog r R y∂μ at hU
  rw [integral_congr_ae hSame] at hU
  change actualAnnularLog r R z=∫y,(sphere (0:ℂ) r).indicator (1:ℂ→ℝ) y∂μ at hU
  rw [integral_indicator_one isClosed_sphere.measurableSet] at hU
  change μ (sphere 0 r)=_
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
  congr 1
  change μ.real (sphere 0 r)=_
  rw [←hU,actualAnnularLog,Real.log_div (ne_of_gt (hr.trans hR)) (ne_of_gt (hr.trans hzr)),
    Real.log_div (ne_of_gt (hr.trans hR)) hr.ne']

#print axioms actualComplexAnnulus_frontier_subset
#print axioms actualAnnularLog_harmonic
#print axioms actual_annular_inner_hit
end Caloric.Actual
