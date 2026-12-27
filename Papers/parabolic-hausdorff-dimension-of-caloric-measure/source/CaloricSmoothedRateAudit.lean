import Caloric.ActualHeatWindow
import Caloric.ActualHeatTrace
import Caloric.ActualHeatTraceLimit
import Caloric.ActualSourceFubini
import Caloric.ActualMollifier
import Caloric.ActualMollifierBand
import Caloric.ActualMollifierFubini
import Caloric.ActualMollifierSourceBudget
import Caloric.ActualSmoothedRateBudget
import Caloric.ActualSmoothHalfspace
import Caloric.ActualContactRateReceiver

#print axioms Caloric.Actual.shiftedPhysicalHeat_nonneg
#print axioms Caloric.Actual.shiftedPhysicalHeat_joint_measurable
#print axioms Caloric.Actual.shiftedPhysicalHeat_measurable
#print axioms Caloric.Actual.physical_heat_mass_time_le_one
#print axioms Caloric.Actual.physical_heat_window_bound
#print axioms Caloric.Actual.physical_heat_window_integrable
#print axioms Caloric.Actual.physical_heat_test_window
#print axioms Caloric.Actual.physical_heat_compact_integrable
#print axioms Caloric.Actual.physical_heat_joint_integrable
#print axioms Caloric.Actual.actualHeatTrace_continuous
#print axioms Caloric.Actual.actualHeatTrace_zero
#print axioms Caloric.Actual.actualHeatTrace_eq_integral
#print axioms Caloric.Actual.positiveTimeCut_contDiff
#print axioms Caloric.Actual.positiveTimeCut_zero
#print axioms Caloric.Actual.positiveTimeCut_one
#print axioms Caloric.Actual.positiveTimeCut_range
#print axioms Caloric.Actual.positiveTimeCut_monotone
#print axioms Caloric.Actual.positiveTimeCut_deriv_nonneg
#print axioms Caloric.Actual.positiveTimeCut_deriv_off
#print axioms Caloric.Actual.positiveTimeCut_deriv_compact
#print axioms Caloric.Actual.positiveTimeCut_deriv_integral_one
#print axioms Caloric.Actual.actualTimeSequence_pos
#print axioms Caloric.Actual.actualTimeSequence_tendsto
#print axioms Caloric.Actual.actual_positive_cut_approx_identity
#print axioms Caloric.Actual.actual_heat_trace_cut_limit
#print axioms Caloric.Actual.actual_heat_source_joint_integrable
#print axioms Caloric.Actual.actual_exitConvolution_test_fubini
#print axioms Caloric.Actual.actual_G_test_subtraction
#print axioms Caloric.Actual.actualBaseMollifier_contDiff
#print axioms Caloric.Actual.actualBaseMollifier_nonneg
#print axioms Caloric.Actual.actualBaseMollifier_integral
#print axioms Caloric.Actual.actualBaseMollifier_compact
#print axioms Caloric.Actual.actualMollifier_contDiff
#print axioms Caloric.Actual.actualMollifier_nonneg
#print axioms Caloric.Actual.actualMollifier_support_radius
#print axioms Caloric.Actual.actualMollifier_compact
#print axioms Caloric.Actual.actualMollifier_radius_zero
#print axioms Caloric.Actual.actualMollifier_bound
#print axioms Caloric.Actual.actualParaUnscale_map_volume
#print axioms Caloric.Actual.actualMollifier_integral
#print axioms Caloric.Actual.ordinaryGreen_measurable
#print axioms Caloric.Actual.ordinaryGreen_bounds
#print axioms Caloric.Actual.ordinaryGreen_locallyIntegrable
#print axioms Caloric.Actual.actualSmoothV_contDiff
#print axioms Caloric.Actual.actualSmoothGreen_integrand_integrable
#print axioms Caloric.Actual.actualSmoothF_integrable
#print axioms Caloric.Actual.actualSmoothF_nonneg
#print axioms Caloric.Actual.actualSmoothV_positive
#print axioms Caloric.Actual.actualMollifier_shift_mass
#print axioms Caloric.Actual.actualMollifier_reverse_shift_mass
#print axioms Caloric.Actual.actualMollifier_source_support
#print axioms Caloric.Actual.actualSmoothF_global_bound
#print axioms Caloric.Actual.actualSmoothF_contact_band
#print axioms Caloric.Actual.actualSmoothV_contact_band
#print axioms Caloric.Actual.sourceKernel_joint_measurable
#print axioms Caloric.Actual.sourceKernel_nonneg
#print axioms Caloric.Actual.sourceKernel_integrable
#print axioms Caloric.Actual.sourceKernel_integral_one
#print axioms Caloric.Actual.sourceKernel_lintegral_eq
#print axioms Caloric.Actual.actualSmoothF_measurable
#print axioms Caloric.Actual.actual_mollifier_weight_fubini
#print axioms Caloric.Actual.sourceAverage_mono
#print axioms Caloric.Actual.sourceAverage_const
#print axioms Caloric.Actual.actual_source_weight_upper
#print axioms Caloric.Actual.actual_source_weight_lower
#print axioms Caloric.Actual.actualSmoothF_continuous
#print axioms Caloric.Actual.weightedSmooth_integrable
#print axioms Caloric.Actual.weightedSmooth_logV_integrable
#print axioms Caloric.Actual.actual_smooth_mass_bounds
#print axioms Caloric.Actual.actual_log_mul_pow
#print axioms Caloric.Actual.actual_weighted_log_bound
#print axioms Caloric.Actual.actual_smooth_entropy_finite_bound
#print axioms Caloric.Actual.actual_smooth_negative_logV_finite_bound
#print axioms Caloric.Actual.elapsedExitMeasure_univ_le_one
#print axioms Caloric.Actual.actualSmoothGreen_upper
#print axioms Caloric.Actual.actualSmoothV_positive_halfspace
#print axioms Caloric.Actual.actual_contact_rate_receiver
