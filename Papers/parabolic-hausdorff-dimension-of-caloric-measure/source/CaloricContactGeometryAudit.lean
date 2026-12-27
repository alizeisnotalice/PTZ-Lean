import Caloric.ContactJacobian
import Caloric.ActualAreaReceiver
import Caloric.ActualContactSelect
import Caloric.ActualContactDerivatives
import Caloric.ActualMatrixContact
import Caloric.ActualSpatialHessian
import Caloric.ActualContactJacobian
import Caloric.ActualContactCover
import Caloric.ActualOpeningThreshold
import Caloric.ActualContactTaylor
import Caloric.ActualContactEnergyBudget
import Caloric.ActualContactAreaLoss
import Caloric.ActualLossCauchy
import Caloric.ActualLossScalar
import Caloric.ActualContactLossBound
import Caloric.ActualOpeningSpectrum
import Caloric.ActualLiteralContactCover
import Caloric.ActualLiteralContactLoss

#print axioms Caloric.contact_block_jacobian
#print axioms Caloric.contact_jacobian
#print axioms Caloric.Actual.contact_cover_measure_domination
#print axioms Caloric.Actual.contact_cover_weighted_lintegral
#print axioms Caloric.Actual.contact_cover_weighted_integral
#print axioms Caloric.Actual.contactRadius_pos
#print axioms Caloric.Actual.contactRadius_sq_gt
#print axioms Caloric.Actual.exists_firstContact
#print axioms Caloric.Actual.firstContact_bounds
#print axioms Caloric.Actual.firstContact_gradient
#print axioms Caloric.Actual.firstContact_map_eq
#print axioms Caloric.Actual.globalMax_second_deriv_nonpos
#print axioms Caloric.Actual.firstContact_timeDerivative
#print axioms Caloric.Actual.norm_line_sq
#print axioms Caloric.Actual.firstContact_directionalSecond_le
#print axioms Caloric.Actual.nonneg_prod_le_arith_power
#print axioms Caloric.Actual.contact_psd_product_bound
#print axioms Caloric.Actual.gradientRestriction_inner
#print axioms Caloric.Actual.spatialGradient_eq_restriction
#print axioms Caloric.Actual.timeDerivative_eq_deriv
#print axioms Caloric.Actual.fderiv_smooth_two
#print axioms Caloric.Actual.smooth_spatialGradient
#print axioms Caloric.Actual.fullGradientDerivative_eq
#print axioms Caloric.Actual.spatialHessian_inner
#print axioms Caloric.Actual.spatialHessian_symmetric
#print axioms Caloric.Actual.directionalSecond_eq_hessian
#print axioms Caloric.Actual.firstContact_hessian_le
#print axioms Caloric.Actual.HessianMatrix_apply
#print axioms Caloric.Actual.HessianMatrix_transpose
#print axioms Caloric.Actual.contactSpatialBlock_posSemidef
#print axioms Caloric.Actual.contactMap_hasFDerivAt
#print axioms Caloric.Actual.fderiv_spaceTime_split
#print axioms Caloric.Actual.contactTimeDerivative_factor
#print axioms Caloric.Actual.spatialBasis_coord
#print axioms Caloric.Actual.contactSpatial_left_coord
#print axioms Caloric.Actual.contactSpatial_right_coord
#print axioms Caloric.Actual.contactRow_dot
#print axioms Caloric.Actual.contactMap_actual_matrix
#print axioms Caloric.Actual.actual_contactJacobian_eq
#print axioms Caloric.Actual.contact_trace_heatDefect
#print axioms Caloric.Actual.actual_contactJacobian_bounds
#print axioms Caloric.Actual.spatialHessian_continuous
#print axioms Caloric.Actual.timeDerivative_continuous
#print axioms Caloric.Actual.contactAdmissible_closed
#print axioms Caloric.Actual.firstContact_admissible
#print axioms Caloric.Actual.actual_contact_cover
#print axioms Caloric.Actual.contactMap_continuous
#print axioms Caloric.Actual.contactLoss_mem_Icc
#print axioms Caloric.Actual.rayleighSet_nonempty
#print axioms Caloric.Actual.rayleigh_inner_bound
#print axioms Caloric.Actual.rayleighSet_bddAbove
#print axioms Caloric.Actual.rayleighMax_le_iff
#print axioms Caloric.Actual.rayleighMax_diff_le
#print axioms Caloric.Actual.rayleighMax_continuous
#print axioms Caloric.Actual.contactOpening_ge
#print axioms Caloric.Actual.contactOpening_slope
#print axioms Caloric.Actual.contactOpening_continuous
#print axioms Caloric.Actual.contactOpening_le_iff
#print axioms Caloric.Actual.contact_ordinary_jets
#print axioms Caloric.Actual.compact_fderiv_bound
#print axioms Caloric.Actual.compact_ordinary_taylor
#print axioms Caloric.Actual.contactMap_taylor_bound
#print axioms Caloric.Actual.contactB_square_bound
#print axioms Caloric.Actual.compact_plateau_above_time
#print axioms Caloric.Actual.actual_square_heat_chain
#print axioms Caloric.Actual.integral_restrict_of_point_support
#print axioms Caloric.Actual.actual_contact_local_energy
#print axioms Caloric.Actual.contactB_eq_ordinary_sum
#print axioms Caloric.Actual.actual_contactB_integral
#print axioms Caloric.Actual.contactMap_contDiff_one
#print axioms Caloric.Actual.contactJacobian_continuous
#print axioms Caloric.Actual.contactLoss_measurable
#print axioms Caloric.Actual.compact_restrict_integrable
#print axioms Caloric.Actual.compact_restrict_bounded_mul
#print axioms Caloric.Actual.contactLoss_bounds_on
#print axioms Caloric.Actual.actual_contact_area_inequality
#print axioms Caloric.Actual.actual_contact_area_loss_difference
#print axioms Caloric.Actual.contactJetEnergy_continuous
#print axioms Caloric.Actual.contactB_continuous
#print axioms Caloric.Actual.contactLoss_weighted_cauchy
#print axioms Caloric.Actual.opening_loss_absorb
#print axioms Caloric.Actual.actual_contact_loss_taylor_integral
#print axioms Caloric.Actual.actual_contact_loss_uniform
#print axioms Caloric.Actual.actualSpatialHessian_isSymmetric
#print axioms Caloric.Actual.rayleighMax_topEigenvalue
#print axioms Caloric.Actual.contactOpening_literal_eigenvalue
#print axioms Caloric.Actual.actual_literal_contact_cover
#print axioms Caloric.Actual.actual_literal_contact_loss
