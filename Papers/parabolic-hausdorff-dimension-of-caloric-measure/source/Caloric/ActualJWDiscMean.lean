import Caloric.ActualJWExteriorMean
import Caloric.ActualJWAnnularHarnack
import Caloric.ActualJWNonboundaryLevel
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-! Exact average Green value around a real circular obstacle.
For all radii beyond the inner compact support, every pole in the
inner piece contributes log(radius), by the genuine logarithmic
circle-average identity. The far piece contributes its central
harmonic value. The annular zero boundary trace forces the Robin
constant, with no boundary atom or density premise. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

theorem jwExteriorPotential_enclosing_circleMean (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(c:ℂ){r R:ℝ}(hr:0≤r)(hR:r<R)
    (hInside:∀a∈K,‖a-c‖≤r):
    Real.circleAverage (jwExteriorPotential μ K) c R=(μ K).toReal*Real.log R:=by
  let ν:=μ.restrict K
  let η:Measure ℝ:=volume.restrict (Ioc 0 (2*π))
  letI:IsFiniteMeasure η:=⟨by unfold η;rw [Measure.restrict_apply_univ,Real.volume_Ioc];exact ENNReal.ofReal_lt_top⟩
  let F (θ:ℝ)(a:ℂ):ℝ:=jwExteriorLog (circleMap c R θ) a
  have hR0:0<R:=hr.trans_lt hR
  have hSep(θ:ℝ)(a:ℂ)(ha:a∈K):R-r≤‖circleMap c R θ-a‖ ∧ ‖circleMap c R θ-a‖≤R+r:=by
    have hN:‖circleMap c R θ-c‖=R:=by
      rw [circleMap_sub_center,norm_circleMap_zero,abs_of_pos hR0]
    have hL:=norm_add_le (circleMap c R θ-a) (a-c)
    have hU:=norm_add_le (circleMap c R θ-c) (c-a)
    rw [sub_add_sub_cancel,hN] at hL
    rw [sub_add_sub_cancel,hN,norm_sub_rev c a] at hU
    constructor <;> linarith [hInside a ha]
  have hMeas:Measurable (Function.uncurry F):=by
    unfold F Function.uncurry jwExteriorLog
    exact Real.measurable_log.comp
      (((continuous_circleMap c R).measurable.comp measurable_fst).sub measurable_snd).norm
  have hI:Integrable (Function.uncurry F) (η.prod ν):=by
    apply Integrable.of_bound hMeas.aestronglyMeasurable
      (|Real.log (R-r)|+|Real.log (R+r)|)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hMeas.norm measurable_const)).2
    exact ae_of_all η fun θ=>by
      filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
      have h:=hSep θ a ha
      have hpos:0<‖circleMap c R θ-a‖:=(sub_pos.mpr hR).trans_le h.1
      have hLo:=Real.log_le_log (sub_pos.mpr hR) h.1
      have hU:=Real.log_le_log hpos h.2
      change ‖Real.log ‖circleMap c R θ-a‖‖≤_
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (R-r)),abs_nonneg (Real.log (R+r))],
        by linarith [le_abs_self (Real.log (R+r)),abs_nonneg (Real.log (R-r))]⟩
  rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le two_pi_pos.le]
  change (2*π)⁻¹*(∫θ,∫a,F θ a∂ν∂η)=_
  rw [integral_integral_swap hI,←integral_const_mul]
  calc
    _=∫ _ in K,Real.log R∂μ:=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
      have hA:a∈closedBall c |R|:=by
        simpa [mem_closedBall,dist_eq_norm,abs_of_pos hR0] using (hInside a ha).trans hR.le
      have hh:=circleAverage_log_norm_sub_const_of_mem_closedBall hA
      rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le two_pi_pos.le] at hh
      exact hh
    _=_:=by rw [setIntegral_const,smul_eq_mul,Measure.real]

theorem jwTwoPiecePotential_disc_circleMean (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(c:ℂ){r R D:ℝ}
    (hr:0≤r)(hR:r<R)(hD:R<D)(hInner:∀a∈A,‖a-c‖≤r)
    (hFar:∀a∈J,D≤‖a-c‖)(γ:ℝ):
    Real.circleAverage (jwTwoPiecePotential μ A J γ) c R=
      (μ A).toReal*Real.log R+jwExteriorPotential μ J c+γ:=by
  have h0:0<R:=hr.trans_lt hR
  have hI(S:Set ℂ)(hS:IsCompact S)(hOff:∀z∈sphere c |R|,z∉S):
      CircleIntegrable (jwExteriorPotential μ S) c R:=by
    apply ContinuousOn.circleIntegrable'
    intro z hz
    exact (jwExteriorPotential_harmonicAt μ hS (hOff z hz)).1.continuousAt.continuousWithinAt
  have hAI:=hI A hA (fun z hz ha=>by
    have hN:‖z-c‖=R:=by simpa [mem_sphere,dist_eq_norm,abs_of_pos h0] using hz
    linarith [hInner z ha])
  have hJI:=hI J hJ (fun z hz ha=>by
    have hN:‖z-c‖=R:=by simpa [mem_sphere,dist_eq_norm,abs_of_pos h0] using hz
    linarith [hFar z ha])
  obtain ⟨S,hS⟩:=hJ.isBounded.subset_closedBall (0:ℂ)
  have hS':∀a∈J,‖a‖≤S:=fun a ha=>by simpa [mem_closedBall,dist_zero_right] using hS ha
  have hFarMean:=jwExteriorPotential_circleMean μ hJ h0 (δ:=D-R)
    (sub_pos.mpr hD) (fun a ha=>by rw [norm_sub_rev c a];linarith [hFar a ha]) hS'
  change Real.circleAverage (jwExteriorPotential μ A+jwExteriorPotential μ J+(fun _=>γ)) c R=_
  rw [Real.circleAverage_add (hAI.add hJI) (by exact intervalIntegrable_const),
    Real.circleAverage_add hAI hJI,Real.circleAverage_const,
    jwExteriorPotential_enclosing_circleMean μ hA c hr hR hInner,hFarMean]

end Caloric.Actual
