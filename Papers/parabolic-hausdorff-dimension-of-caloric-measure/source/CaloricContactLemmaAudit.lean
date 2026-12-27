import Caloric.ActualOuterPotential
import Caloric.ActualCenteredPowerIntegral
import Caloric.ActualAmbientDimension
import Caloric.ActualHeatDifferentialCore
import Caloric.ActualHeatDerivativeDecay
import Caloric.ActualUnitTaylor
import Caloric.ActualKernelTaylor
import Caloric.ActualPastKernel
import Caloric.ActualPastTaylorIntegral
import Caloric.ActualContactGrowth
import Caloric.ActualContactLemma

#print axioms Caloric.Actual.outerPotentialRadius_pos
#print axioms Caloric.Actual.outerPotentialRadius_succ
#print axioms Caloric.Actual.outerPotentialRadius_tendsto
#print axioms Caloric.Actual.ball_compl_subset_outer_annulus
#print axioms Caloric.Actual.outerPotential_dyadic_bound
#print axioms Caloric.Actual.centered_growth_global
#print axioms Caloric.Actual.centeredLocalCoef_finite
#print axioms Caloric.Actual.centeredOuterCoef_finite
#print axioms Caloric.Actual.actual_bochner_of_norm_bound
#print axioms Caloric.Actual.actual_centered_local_integral
#print axioms Caloric.Actual.actual_centered_integrable
#print axioms Caloric.Actual.actual_centered_outer_integral
#print axioms Caloric.Actual.paraVolumeFactor_pos
#print axioms Caloric.Actual.paraVolume_ball_simple
#print axioms Caloric.Actual.actual_fixed_radius_cover
#print axioms Caloric.Actual.actual_para_ball_dim_le
#print axioms Caloric.Actual.actual_para_ambient_dim_le
#print axioms Caloric.Actual.actual_upperDim_le_ambient
#print axioms Caloric.Actual.physicalHeat_spatial_hasFDerivAt
#print axioms Caloric.Actual.heatKernel_line_deriv
#print axioms Caloric.Actual.heatKernel_time_hasDerivAt
#print axioms Caloric.Actual.heatDerivativeConstant_pos
#print axioms Caloric.Actual.normalizedHeat_derivative_decay
#print axioms Caloric.Actual.heatSpatialGradient_decay
#print axioms Caloric.Actual.heatTime_deriv_zero_lag
#print axioms Caloric.Actual.heatTime_hasDerivAt_off_origin
#print axioms Caloric.Actual.heatTimeDerivative_decay_positive
#print axioms Caloric.Actual.heatKernel_lineSecond_decay
#print axioms Caloric.Actual.actual_unit_second_order_remainder
#print axioms Caloric.Actual.actual_unit_first_difference
#print axioms Caloric.Actual.parabolicRadius_distance
#print axioms Caloric.Actual.parabolicRadius_perturb
#print axioms Caloric.Actual.spatialSecondConstant_pos
#print axioms Caloric.Actual.timeFirstConstant_pos
#print axioms Caloric.Actual.heatKernel_line_hasDerivAt
#print axioms Caloric.Actual.heatKernel_lineFirst_hasDerivAt
#print axioms Caloric.Actual.heatKernel_spatial_remainder
#print axioms Caloric.Actual.heatKernel_time_difference
#print axioms Caloric.Actual.heatKernel_parabolic_remainder
#print axioms Caloric.Actual.paraShift_dist
#print axioms Caloric.Actual.paraShift_time
#print axioms Caloric.Actual.pastHeat_measurable
#print axioms Caloric.Actual.pastGradient_measurable
#print axioms Caloric.Actual.pastHeat_nonneg
#print axioms Caloric.Actual.pastHeat_self
#print axioms Caloric.Actual.pastGradient_self
#print axioms Caloric.Actual.gradientDecayConstant_pos
#print axioms Caloric.Actual.remainderDecayConstant_pos
#print axioms Caloric.Actual.pastHeat_norm_decay
#print axioms Caloric.Actual.pastGradient_norm_decay
#print axioms Caloric.Actual.pastHeat_remainder
#print axioms Caloric.Actual.pastHeat_integrable_from_convolution
#print axioms Caloric.Actual.pastHeat_integral_eq_convolution
#print axioms Caloric.Actual.pastGradient_integrable
#print axioms Caloric.Actual.pastTaylorError_measurable
#print axioms Caloric.Actual.centeredOuterCoef_scale
#print axioms Caloric.Actual.centeredOuterCoef_scale_real
#print axioms Caloric.Actual.actual_power_balance
#print axioms Caloric.Actual.pastTaylorConstant_nonneg
#print axioms Caloric.Actual.actual_inner_integral_right
#print axioms Caloric.Actual.actual_past_far_remainder_integral
#print axioms Caloric.Actual.actual_past_integrated_taylor
#print axioms Caloric.Actual.contactGrowthConst_nonneg
#print axioms Caloric.Actual.actual_G_taylor_upper
#print axioms Caloric.Actual.actual_nonnegative_tangent_zero
#print axioms Caloric.Actual.actual_contact_growth_at
#print axioms Caloric.Actual.uniform_centered_growth_global
#print axioms Caloric.Actual.actual_contact_lemma
