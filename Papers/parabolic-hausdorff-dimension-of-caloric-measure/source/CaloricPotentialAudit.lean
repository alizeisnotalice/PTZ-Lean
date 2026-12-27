import Caloric.ActualHeatDecay
import Caloric.ActualDyadicPotential
import Caloric.ActualHeatSemigroup
import Caloric.ActualFuturePotential
import Caloric.ActualPotentialLossBound
import Caloric.ActualPotentialGeometry
import Caloric.ActualPotentialTail
import Caloric.ActualPotentialContinuity
import Caloric.ActualInteriorExhaustion
import Caloric.ActualPotentialRealStep
import Caloric.ActualCappedGridStop
import Caloric.ActualGridPotentialStep
import Caloric.ActualPotentialGridStop
import Caloric.ActualPotentialStop
import Caloric.ActualElapsedDomain
import Caloric.ActualPotentialContactZero
import Caloric.ActualDensityCarrier
import Caloric.ActualContactCarrier

#print axioms Caloric.Actual.heatConstant_pos
#print axioms Caloric.Actual.gaussianPolynomialConstant_ge_one
#print axioms Caloric.Actual.gaussianPolynomial_bound
#print axioms Caloric.Actual.heatKernel_scaled
#print axioms Caloric.Actual.heatKernel_polynomial_decay
#print axioms Caloric.Actual.heatKernel_decay
#print axioms Caloric.Actual.potentialRadius_pos
#print axioms Caloric.Actual.potentialRadius_le
#print axioms Caloric.Actual.potentialRadius_succ
#print axioms Caloric.Actual.potentialRadius_tendsto
#print axioms Caloric.Actual.actualPotentialAnnulus_measurable
#print axioms Caloric.Actual.ball_diff_singleton_subset_dyadic
#print axioms Caloric.Actual.localPotential_dyadic_bound
#print axioms Caloric.Actual.heatKernel_translate_lintegral_one
#print axioms Caloric.Actual.spatial_heat_square_completion
#print axioms Caloric.Actual.heatKernel_product_square
#print axioms Caloric.Actual.heatKernel_semigroup
#print axioms Caloric.Actual.heatExpectation_lintegral
#print axioms Caloric.Actual.heatKernel_shifted_semigroup
#print axioms Caloric.Actual.futurePotential_joint_measurable
#print axioms Caloric.Actual.futurePotential_slice_measurable
#print axioms Caloric.Actual.passedSource_measurable
#print axioms Caloric.Actual.futurePotential_transition
#print axioms Caloric.Actual.futurePotential_loss
#print axioms Caloric.Actual.heatTailConstant_pos
#print axioms Caloric.Actual.heatKernel_small_spatial_tail
#print axioms Caloric.Actual.futurePotential_passed_source_bound
#print axioms Caloric.Actual.heatKernel_continuousAt_off_origin
#print axioms Caloric.Actual.heatSourceKernel_measurable
#print axioms Caloric.Actual.heatSourceKernel_zero
#print axioms Caloric.Actual.heatSourceKernel_nonneg
#print axioms Caloric.Actual.heatSourceKernel_continuousAt
#print axioms Caloric.Actual.heatSourceKernel_decay
#print axioms Caloric.Actual.restricted_all_center_growth
#print axioms Caloric.Actual.heatDecayConstant_pos
#print axioms Caloric.Actual.heatSource_far_bound
#print axioms Caloric.Actual.heatSource_local_bound
#print axioms Caloric.Actual.heatSource_uniform_small_tail
#print axioms Caloric.Actual.heatSource_integrable_uniform
#print axioms Caloric.Actual.actualPotentialReal_ofReal
#print axioms Caloric.Actual.actualPotential_continuous
#print axioms Caloric.Actual.potentialBCF_apply
#print axioms Caloric.Actual.innerDistanceDomain_open
#print axioms Caloric.Actual.innerDistanceDomain_subset
#print axioms Caloric.Actual.exitTime_mono_domain
#print axioms Caloric.Actual.cappedExitTime_coe
#print axioms Caloric.Actual.cappedExitTime_le_horizon
#print axioms Caloric.Actual.cappedExitTime_measurable
#print axioms Caloric.Actual.past_segment_positive_distance
#print axioms Caloric.Actual.interiorScale_pos
#print axioms Caloric.Actual.interiorScale_tendsto
#print axioms Caloric.Actual.cappedExitTime_inner_tendsto
#print axioms Caloric.Actual.actualPotential_real_loss
#print axioms Caloric.Actual.actualPotential_real_passed_source_bound
#print axioms Caloric.Actual.exitGridIndex_le_cap
#print axioms Caloric.Actual.exitGrid_before_index
#print axioms Caloric.Actual.exitGridApprox_tendsto_capped
#print axioms Caloric.Actual.gridTime_add_step
#print axioms Caloric.Actual.gridStep_pos
#print axioms Caloric.Actual.gridStep_tendsto
#print axioms Caloric.Actual.gridStep_cubic_total
#print axioms Caloric.Actual.gridStep_cubic_total_tendsto
#print axioms Caloric.Actual.grid_telescope
#print axioms Caloric.Actual.trajectory_origin_forward
#print axioms Caloric.Actual.preExitEvent_measurable
#print axioms Caloric.Actual.preExitEvent_actual_past
#print axioms Caloric.Actual.preExitEvent_distance
#print axioms Caloric.Actual.actualPotential_preExit_step
#print axioms Caloric.Actual.potentialPath_variable_measurable
#print axioms Caloric.Actual.potentialPath_time_continuous
#print axioms Caloric.Actual.actualPotential_inner_capped_stop
#print axioms Caloric.Actual.actualPotential_capped_stop
#print axioms Caloric.Actual.actualPotential_zero_after
#print axioms Caloric.Actual.actualPotential_stop_exit
#print axioms Caloric.Actual.elapsed_unelapsed
#print axioms Caloric.Actual.unelapsed_elapsed
#print axioms Caloric.Actual.unelapsedCoordinate_isometry
#print axioms Caloric.Actual.actualElapsedDomain_open
#print axioms Caloric.Actual.actualElapsedDomain_origin
#print axioms Caloric.Actual.actualElapsedDomain_compl_nonempty
#print axioms Caloric.Actual.unelapsed_trajectory_origin
#print axioms Caloric.Actual.elapsed_actual_exitTime
#print axioms Caloric.Actual.elapsedExitMeasure_origin
#print axioms Caloric.Actual.elapsedExitMeasure_origin_identity
#print axioms Caloric.Actual.actualPotential_contact_identity
#print axioms Caloric.Actual.actual_survivingHeat_contact_zero_ae
#print axioms Caloric.Actual.measure_ball_measurable
#print axioms Caloric.Actual.boundedDensity_measurable
#print axioms Caloric.Actual.infiniteDensity_measurable
#print axioms Caloric.Actual.infiniteDensity_witness
#print axioms Caloric.Actual.exists_badDensity_cover
#print axioms Caloric.Actual.enlarged_ball_ediam_le
#print axioms Caloric.Actual.infiniteDensity_hausdorff_zero
#print axioms Caloric.Actual.infiniteDensity_dim_le
#print axioms Caloric.Actual.boundedDensity_real
#print axioms Caloric.Actual.positive_compact_density_carrier
#print axioms Caloric.Actual.survivingHeatReal_joint_measurable
#print axioms Caloric.Actual.actual_contact_compact_zero
