import Caloric.ActualPairReflect
import Caloric.ActualPairPhaseState
import Caloric.ActualPairAttemptReceiver
import Caloric.ActualPairOpenGate
import Caloric.ActualWindowTransfer
import Caloric.ActualPairReleaseFlow
import Caloric.ActualPairClosedGate
import Caloric.ActualPairTerminalFlow
import Caloric.ActualRenewalInfiniteInput
import Caloric.ActualPairSteadyIdentity
import Caloric.ActualPairUnitInput
import Caloric.ActualPairFullPureOutput

#print axioms Caloric.Actual.symmetricPair_closed
#print axioms Caloric.Actual.symmetricPair_neg_iff
#print axioms Caloric.Actual.symmetricPair_domain_reflect
#print axioms Caloric.Actual.reflectSpatialTrajectory
#print axioms Caloric.Actual.symmetricPair_exit_reflect
#print axioms Caloric.Actual.pairSideTest_measurable
#print axioms Caloric.Actual.pairSideTest_reflect
#print axioms Caloric.Actual.pairSideExpect_measurable
#print axioms Caloric.Actual.actual_pair_midpoint_equal
#print axioms Caloric.Actual.physicalPair_closed
#print axioms Caloric.Actual.pairPoint_mem
#print axioms Caloric.Actual.linePoint_injective
#print axioms Caloric.Actual.pairPoint_coord
#print axioms Caloric.Actual.physicalPair_is_two
#print axioms Caloric.Actual.pairOpenState_measurable
#print axioms Caloric.Actual.pairAgeState_measurable
#print axioms Caloric.Actual.pair_openState_cycle
#print axioms Caloric.Actual.pair_openState_live
#print axioms Caloric.Actual.pair_openState_residual
#print axioms Caloric.Actual.pair_staticDomain_eq
#print axioms Caloric.Actual.pair_closure_releaseFrame
#print axioms Caloric.Actual.pair_shift_releaseFrame
#print axioms Caloric.Actual.pair_staticReturn_releaseFrame
#print axioms Caloric.Actual.pair_stateNext_time
#print axioms Caloric.Actual.pair_stateNext_coord
#print axioms Caloric.Actual.pairAttemptGate_measurable
#print axioms Caloric.Actual.physical_pair_attempt_density_law
#print axioms Caloric.Actual.pairPhysicalKernel_apply
#print axioms Caloric.Actual.actual_pair_attempt_transport
#print axioms Caloric.Actual.lintegral_reflected_unit_interval
#print axioms Caloric.Actual.pairOpenAge_measurable
#print axioms Caloric.Actual.pairOpenAge_gate
#print axioms Caloric.Actual.pairOpenAge_disjoint
#print axioms Caloric.Actual.pairAge_open_reflection
#print axioms Caloric.Actual.pairAttempt_lintegral
#print axioms Caloric.Actual.actual_pair_openAttempt_integral
#print axioms Caloric.Actual.pairLabelAttempt_nonpos
#print axioms Caloric.Actual.older_openAge_term_zero
#print axioms Caloric.Actual.earlierWindow_tsum
#print axioms Caloric.Actual.actual_window_Tonelli
#print axioms Caloric.Actual.actual_window_Tonelli_variable_target
#print axioms Caloric.Actual.pairReleaseWeightMeasure_integral
#print axioms Caloric.Actual.pairWindowKernel_measurable
#print axioms Caloric.Actual.pairWindowKernel_old_zero
#print axioms Caloric.Actual.pairRetryKernel_integral
#print axioms Caloric.Actual.pair_label_return_reindexed
#print axioms Caloric.Actual.pairLabelReturn_fixed_measurable
#print axioms Caloric.Actual.actual_pair_release_flow
#print axioms Caloric.Actual.pairSwitchAges_null
#print axioms Caloric.Actual.pairClosedWindowAge_measurable
#print axioms Caloric.Actual.pairClosedWindowAge_disjoint
#print axioms Caloric.Actual.pairClosedGate_iff_off_switch
#print axioms Caloric.Actual.pairClosedGate_measure_ae
#print axioms Caloric.Actual.lintegral_translated_open_interval
#print axioms Caloric.Actual.actual_pair_closedAttempt_integral
#print axioms Caloric.Actual.pairClosedWindowKernel_measurable
#print axioms Caloric.Actual.pairTerminalKernel_integral
#print axioms Caloric.Actual.pastAndPresentWindow_tsum
#print axioms Caloric.Actual.later_release_cannot_terminal
#print axioms Caloric.Actual.pair_closed_return_reindexed
#print axioms Caloric.Actual.pairClosedReturn_fixed_measurable
#print axioms Caloric.Actual.pairClosedWeightMeasure_integral
#print axioms Caloric.Actual.actual_pair_terminal_flow
#print axioms Caloric.Actual.actual_subkernel_iterate_sum
#print axioms Caloric.Actual.renewalFullOutputMeasure_sum
#print axioms Caloric.Actual.renewalFullOutputMeasure_series_sum
#print axioms Caloric.Actual.pairReleaseWeightMeasure_add
#print axioms Caloric.Actual.pairClosedWeightMeasure_add
#print axioms Caloric.Actual.actual_bind_finset_sum
#print axioms Caloric.Actual.actual_pair_label_stage_law
#print axioms Caloric.Actual.actual_tsum_iSup_nat_mono
#print axioms Caloric.Actual.actual_pair_steady_release_law
#print axioms Caloric.Actual.pairAbsoluteClosed_disjoint
#print axioms Caloric.Actual.pairAbsolute_open_closed_ae
#print axioms Caloric.Actual.pairDirectOpen_integral
#print axioms Caloric.Actual.pairDirectClosed_integral
#print axioms Caloric.Actual.actual_pair_unit_input_partition
#print axioms Caloric.Actual.pairOpenPiece_live_ae
#print axioms Caloric.Actual.pairAgeState_closed
#print axioms Caloric.Actual.pairClosedPiece_carrier_ae
#print axioms Caloric.Actual.pairDirectOpen_restrict_closed
#print axioms Caloric.Actual.pairDirectClosed_restrict_closed
#print axioms Caloric.Actual.pairRetryKernel_at_closed
#print axioms Caloric.Actual.pairTerminalKernel_at_closed
#print axioms Caloric.Actual.pairDirectClosed_bind_zero
#print axioms Caloric.Actual.pairClosedPure_iterate_terminal_zero
#print axioms Caloric.Actual.actual_iterate_add
#print axioms Caloric.Actual.actual_pair_full_pure_output
#print axioms Caloric.Actual.actual_measure_sum_series_reorder
#print axioms Caloric.Actual.actual_bind_add_measurable
#print axioms Caloric.Actual.actual_measure_bool_sum
