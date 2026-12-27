import Caloric.ActualStaticPairExit
import Caloric.ActualStaticPairMeasure
import Caloric.ActualKernelJensen
import Caloric.ActualReleaseAttempt
import Caloric.ActualReleaseMass
import Caloric.ActualReleaseJointDensity
import Caloric.ActualReleaseFlux
import Caloric.ActualReleaseError
import Caloric.ActualPositiveErrorTools

#print axioms Caloric.Actual.staticPairDomain_open
#print axioms Caloric.Actual.staticPairTime_joint_measurable
#print axioms Caloric.Actual.staticPairEnd_joint_measurable
#print axioms Caloric.Actual.staticPairTime_finite
#print axioms Caloric.Actual.staticPairEnd_at_point
#print axioms Caloric.Actual.staticPairTime_inside
#print axioms Caloric.Actual.exteriorLeftDomain_open
#print axioms Caloric.Actual.exteriorLeftTime_eq_ray
#print axioms Caloric.Actual.staticPairTime_left_exterior
#print axioms Caloric.Actual.staticPairTime_reflect
#print axioms Caloric.Actual.staticPairEnd_reflect
#print axioms Caloric.Actual.actual_map_restrict_ae_congr
#print axioms Caloric.Actual.staticPairLaw_inside_right
#print axioms Caloric.Actual.staticPairLaw_inside_left
#print axioms Caloric.Actual.staticPairLaw_left_exterior
#print axioms Caloric.Actual.staticPairLaw_left_exterior_other
#print axioms Caloric.Actual.staticPairLaw_reflect
#print axioms Caloric.Actual.staticPairLaw_right_exterior
#print axioms Caloric.Actual.staticPairLaw_right_exterior_other
#print axioms Caloric.Actual.staticPairLaw_measurable
#print axioms Caloric.Actual.joint_rayDensity_measurable
#print axioms Caloric.Actual.staticPairRightDensity_measurable
#print axioms Caloric.Actual.staticPairLeftDensity_measurable
#print axioms Caloric.Actual.staticPairRightDensity_actual
#print axioms Caloric.Actual.staticPairLeftDensity_actual
#print axioms Caloric.Actual.actual_weighted_Jensen
#print axioms Caloric.Actual.kernelRow_measurable
#print axioms Caloric.Actual.kernelAction_measurable
#print axioms Caloric.Actual.kernelWeightedColumn_measurable
#print axioms Caloric.Actual.actual_kernel_weighted_energy
#print axioms Caloric.Actual.actual_kernel_column_energy
#print axioms Caloric.Actual.lineSpaceTime_coord
#print axioms Caloric.Actual.lineSpaceTime_measurable
#print axioms Caloric.Actual.releaseFrame_measurable
#print axioms Caloric.Actual.actual_releaseFrame_law
#print axioms Caloric.Actual.lineJoint_measurable
#print axioms Caloric.Actual.releaseJointTime_measurable
#print axioms Caloric.Actual.releaseJointEnd_measurable
#print axioms Caloric.Actual.actual_releaseAttempt_same_path
#print axioms Caloric.Actual.actual_release_law_apply
#print axioms Caloric.Actual.gaussian_ae_static_pair
#print axioms Caloric.Actual.releaseRightDensity_measurable
#print axioms Caloric.Actual.releaseLeftDensity_measurable
#print axioms Caloric.Actual.actual_release_right_density
#print axioms Caloric.Actual.actual_release_left_density
#print axioms Caloric.Actual.actual_staticPair_mass_one
#print axioms Caloric.Actual.actual_release_mass_one
#print axioms Caloric.Actual.actual_release_density_mass_one
#print axioms Caloric.Actual.releasePDF_measurable
#print axioms Caloric.Actual.releasePDF_gaussian
#print axioms Caloric.Actual.releaseRightDensityLeb_measurable
#print axioms Caloric.Actual.releaseLeftDensityLeb_measurable
#print axioms Caloric.Actual.releaseRightDensityLeb_exact
#print axioms Caloric.Actual.releaseLeftDensityLeb_exact
#print axioms Caloric.Actual.actual_releaseRightDensityLeb_law
#print axioms Caloric.Actual.actual_releaseLeftDensityLeb_law
#print axioms Caloric.Actual.releaseGaussian_nonneg
#print axioms Caloric.Actual.releaseGaussian_displace_mono
#print axioms Caloric.Actual.rayDensity_nonneg_at
#print axioms Caloric.Actual.exteriorRelease_integrable
#print axioms Caloric.Actual.exteriorReleaseFlux_adjacent
#print axioms Caloric.Actual.exteriorReleaseFlux_bound
#print axioms Caloric.Actual.pocketReleaseRightFlux_bound
#print axioms Caloric.Actual.pocketReleaseLeftFlux_bound
#print axioms Caloric.Actual.releaseRightFlux_split
#print axioms Caloric.Actual.lineSpaceTime_neg
#print axioms Caloric.Actual.releasePDF_reflect
#print axioms Caloric.Actual.pocketLeftSafe_reflect
#print axioms Caloric.Actual.staticPairDensity_reflect
#print axioms Caloric.Actual.releaseLeftDensityLeb_reflect
#print axioms Caloric.Actual.pocketReleaseLeftFlux_reflect
#print axioms Caloric.Actual.releaseLeftFlux_split
#print axioms Caloric.Actual.actual_release_total_density_bound
#print axioms Caloric.Actual.exteriorReleaseFlux_measurable
#print axioms Caloric.Actual.exteriorReleaseFlux_zero_nonpos
#print axioms Caloric.Actual.exteriorReleaseFlux_displaced_le
#print axioms Caloric.Actual.rayDensity_lintegral_one
#print axioms Caloric.Actual.exteriorReleaseFlux_mass
#print axioms Caloric.Actual.exteriorReleaseFlux_adjacent_mass
#print axioms Caloric.Actual.exteriorReleaseFlux_displacement_mass
#print axioms Caloric.Actual.releaseGaussian_uniform_bound
#print axioms Caloric.Actual.actual_displaced_exterior_error
#print axioms Caloric.Actual.actual_pocketFlux_measurable
#print axioms Caloric.Actual.pairOutputError_bound
#print axioms Caloric.Actual.actual_release_pair_comparison_error
#print axioms Caloric.Actual.pairOutputError_eq_edist
#print axioms Caloric.Actual.pairOutputError_mul_left
#print axioms Caloric.Actual.pairOutputError_add_same
#print axioms Caloric.Actual.pairOutputError_le_of_two
#print axioms Caloric.Actual.le_add_pairOutputError_left
#print axioms Caloric.Actual.le_add_pairOutputError_right
#print axioms Caloric.Actual.pairOutputError_add_le
#print axioms Caloric.Actual.pairOutputError_tsum_le
#print axioms Caloric.Actual.pairOutputError_lintegral_le
