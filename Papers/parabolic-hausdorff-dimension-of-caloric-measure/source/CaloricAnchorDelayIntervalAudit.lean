import Caloric.ActualJointExit
import Caloric.ActualPointReturn
import Caloric.ActualLaplaceDefect
import Caloric.ActualAnchorDefectReturn
import Caloric.ActualAnchorGaussianCost
import Caloric.ActualAnchorTrial
import Caloric.ActualAnchorLiteralDelay
import Caloric.ActualIntervalMoments
import Caloric.ActualIntervalStop
import Caloric.ActualIntervalExitLaw
import Caloric.ActualPairRayScalar
import Caloric.ActualStaticRayBound

#print axioms Caloric.Actual.clockTime_joint_continuous
#print axioms Caloric.Actual.actual_trajectory_all_continuous
#print axioms Caloric.Actual.joint_closed_hit_by
#print axioms Caloric.Actual.actual_exitTime_joint_measurable
#print axioms Caloric.Actual.deterministic_full_frame_law
#print axioms Caloric.Actual.clockTime_add
#print axioms Caloric.Actual.actual_trajectory_restart
#print axioms Caloric.Actual.exitTime_restart_le
#print axioms Caloric.Actual.exitTime_restart_eq
#print axioms Caloric.Actual.spatialPath_neg_measurable
#print axioms Caloric.Actual.realPath_neg_measurable
#print axioms Caloric.Actual.scalarPath_neg
#print axioms Caloric.Actual.wienerLaw_neg
#print axioms Caloric.Actual.actual_wiener_neg
#print axioms Caloric.Actual.pointReturnDomain_open
#print axioms Caloric.Actual.pointReturnDomain_compl_nonempty
#print axioms Caloric.Actual.pointReturnTime_clock
#print axioms Caloric.Actual.pointReturnTime_measurable
#print axioms Caloric.Actual.pointReturnTime_at_anchor
#print axioms Caloric.Actual.pointReturnTime_zero
#print axioms Caloric.Actual.ray_to_point_return
#print axioms Caloric.Actual.pointReturnTime_reflect
#print axioms Caloric.Actual.actual_point_return_finite
#print axioms Caloric.Actual.laplaceDefect_measurable
#print axioms Caloric.Actual.laplaceDefect_nonneg
#print axioms Caloric.Actual.laplaceDefect_le_one
#print axioms Caloric.Actual.laplaceDefect_zero
#print axioms Caloric.Actual.laplaceDefect_mono
#print axioms Caloric.Actual.laplaceDefect_subadd
#print axioms Caloric.Actual.laplaceDefect_le_elapsed
#print axioms Caloric.Actual.actualDefect_integrable
#print axioms Caloric.Actual.actualExpectedDefect_measurable
#print axioms Caloric.Actual.actualExpectedDefect_mem_Icc
#print axioms Caloric.Actual.actual_ray_defect
#print axioms Caloric.Actual.actual_point_return_defect_eq
#print axioms Caloric.Actual.actual_point_return_defect_le
#print axioms Caloric.Actual.anchorDefectSup_mem_Icc
#print axioms Caloric.Actual.anchorDefectSup_ge
#print axioms Caloric.Actual.restartTimeState_continuous
#print axioms Caloric.Actual.restart_actualState
#print axioms Caloric.Actual.remainingDefect_measurable
#print axioms Caloric.Actual.remainingDefect_mem_Icc
#print axioms Caloric.Actual.remainingDefect_integrable
#print axioms Caloric.Actual.actual_defect_from_anchor_sup
#print axioms Caloric.Actual.actual_displacement_measurable
#print axioms Caloric.Actual.actual_displacement_integral
#print axioms Caloric.Actual.actual_displacement_integrable
#print axioms Caloric.Actual.actual_anchor_displacement_cost
#print axioms Caloric.Actual.actual_anchor_one_trial
#print axioms Caloric.Actual.actual_anchor_sup_defect
#print axioms Caloric.Actual.actual_exitTime_domain_mono
#print axioms Caloric.Actual.actualExpectedDefect_domain_mono
#print axioms Caloric.Actual.scalar_space_one_dist
#print axioms Caloric.Actual.actual_anchor_delay_of_fibers
#print axioms Caloric.Actual.compactAbsorbingTarget_closed
#print axioms Caloric.Actual.compactAbsorbingTarget_contains_fiber
#print axioms Caloric.Actual.actual_literal_anchor_delay
#print axioms Caloric.Actual.actual_literal_anchor_hit
#print axioms Caloric.Actual.actual_defect_ge_infinite_mass
#print axioms Caloric.Actual.actual_literal_anchor_finite_ae
#print axioms Caloric.Actual.actual_anchor_finite_list
#print axioms Caloric.Actual.intervalDomain_open
#print axioms Caloric.Actual.intervalDomain_compl_nonempty
#print axioms Caloric.Actual.interval_frontier_endpoints
#print axioms Caloric.Actual.physical_coordinate_measurable
#print axioms Caloric.Actual.physical_coordinate_map
#print axioms Caloric.Actual.actual_coordinate_moment_one
#print axioms Caloric.Actual.actual_coordinate_moment_two
#print axioms Caloric.Actual.actual_coordinate_integrable
#print axioms Caloric.Actual.actual_coordinate_sq_integrable
#print axioms Caloric.Actual.futureAtTime_measurable
#print axioms Caloric.Actual.futureAtTime_frame
#print axioms Caloric.Actual.actual_strict_exit_future_test
#print axioms Caloric.Actual.actual_strict_exit_first_moment
#print axioms Caloric.Actual.actual_strict_exit_second_moment
#print axioms Caloric.Actual.cappedIntervalTime_measurable
#print axioms Caloric.Actual.cappedIntervalTime_le
#print axioms Caloric.Actual.cappedIntervalPos_measurable
#print axioms Caloric.Actual.cappedIntervalTime_on_exit
#print axioms Caloric.Actual.cappedIntervalTime_on_survive
#print axioms Caloric.Actual.cappedIntervalPos_range
#print axioms Caloric.Actual.cappedIntervalTime_integrable
#print axioms Caloric.Actual.cappedIntervalPos_integrable
#print axioms Caloric.Actual.cappedIntervalPos_sq_integrable
#print axioms Caloric.Actual.actual_interval_stopped_mean
#print axioms Caloric.Actual.actual_interval_stopped_second
#print axioms Caloric.Actual.actual_interval_capped_mean_upper
#print axioms Caloric.Actual.actual_interval_survival
#print axioms Caloric.Actual.actual_interval_exit_finite
#print axioms Caloric.Actual.exactIntervalEnd_measurable
#print axioms Caloric.Actual.actual_interval_end_ae
#print axioms Caloric.Actual.actual_interval_end_mean
#print axioms Caloric.Actual.actual_interval_right_probability
#print axioms Caloric.Actual.releaseGaussian_actual_pdf
#print axioms Caloric.Actual.positive_gaussian_first_moment
#print axioms Caloric.Actual.exteriorAttemptDensity_eq
#print axioms Caloric.Actual.exteriorB_upper
#print axioms Caloric.Actual.exteriorB_integral_eq_J
#print axioms Caloric.Actual.exteriorJ_hasDerivAt
#print axioms Caloric.Actual.rayDensity_half_inverse
#print axioms Caloric.Actual.intervalRightTimeLaw_le_ray
