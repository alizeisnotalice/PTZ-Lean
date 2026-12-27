import Caloric.ActualJWPhysicalContour

noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex
set_option maxHeartbeats 1000000

theorem jwExteriorPotential_unit_upper (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1)(hRad:∀z∈K,‖z‖≤1/2)
    {z:ℂ}(hzOff:z∉K)(hz:‖z‖<1):
    jwExteriorPotential μ K z≤Real.log 2:=by
  have hInt:=jwExteriorLog_integrableOn μ hK hzOff
  have hLe:∀ᵐa∂μ.restrict K,jwExteriorLog z a≤Real.log 2:=by
    filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    unfold jwExteriorLog
    have hNe:z-a≠0:=sub_ne_zero.mpr (fun he=>hzOff (by rw [he];exact ha))
    apply Real.log_le_log (norm_pos_iff.mpr hNe)
    have hN:‖z-a‖≤‖z‖+‖a‖:=norm_sub_le _ _
    linarith only [hN,hz,hRad a ha]
  have hI:=integral_mono_ae hInt (integrable_const (Real.log 2)) hLe
  change jwExteriorPotential μ K z≤∫_,Real.log 2∂μ.restrict K at hI
  rwa [integral_const,Measure.real,Measure.restrict_apply_univ,hMass,ENNReal.toReal_one,one_smul] at hI

theorem JWPhysicalLevelContour.height_upper {μ:Measure ℂ}[IsFiniteMeasure μ]
    {K A:Set ℂ}{c:ℂ}{γ B:ℝ}(Q:JWPhysicalLevelContour μ K A c γ B)
    (hK:IsCompact K)(hMass:μ K=1)(hRad:∀z∈K,‖z‖≤1/2)
    (hUnit:ball c Q.outer⊆ball 0 1):Q.level≤γ+Real.log 2:=by
  let z:=jwRadialGraph c (Q.radius∘jwAngleDirection) 0
  have hzN:‖z-c‖=Q.radius (jwAngleDirection 0):=by
    change ‖c+Q.radius (jwAngleDirection 0) • (jwAngleDirection 0).val-c‖=Q.radius (jwAngleDirection 0)
    exact jwPolar_norm c (jwAngleDirection 0) (Q.inner_pos.le.trans (Q.radius_bounds (jwAngleDirection 0)).1.le)
  have hzO:z∈ball c Q.outer:=by
    rw [mem_ball,dist_eq_norm,hzN]
    exact (Q.radius_bounds _).2
  have hzOff:z∉K:=(Q.radial_safe z (by rw [hzN];exact (Q.radius_bounds _).1)
    (by rw [hzN];exact (Q.radius_bounds _).2)).1
  have hz:‖z‖<1:=by simpa only [mem_ball,dist_zero_right] using hUnit hzO
  have hPot:=jwExteriorPotential_unit_upper μ hK hMass hRad hzOff hz
  have hh:=Q.circle_level 0
  change jwExteriorPotential μ K z+γ=Q.level at hh
  calc
    Q.level=jwExteriorPotential μ K z+γ:=hh.symm
    _≤Real.log 2+γ:=add_le_add_left hPot γ
    _=γ+Real.log 2:=add_comm _ _
end Caloric.Actual
