import Caloric.ActualBrownianGerm
import Caloric.ActualPositivePastHit
import Caloric.ActualImmediateReturn
import Caloric.ActualPositiveAnchorHit
import Caloric.ActualGoodScaleReturn
import Caloric.ActualBadScaleCount
import Caloric.ActualGeometricCoverDimension
import Caloric.ActualBadScaleDimension
import Caloric.ActualFreeHeatContinuous
import Caloric.ActualDelayedHitDensity
import Caloric.ActualRegularExitTime
import Caloric.ActualRegularExitConcentration
import Caloric.ActualRegularBoundaryLimit
import Caloric.ActualLocalImmediateTransfer
import Caloric.ActualTransverseDimCover

#print axioms Caloric.Actual.actualGerm_shift_restrict_law
#print axioms Caloric.Actual.actualGerm_shift_limit
#print axioms Caloric.Actual.actualBrownian_germ_zero_one
#print axioms Caloric.Actual.IntervalClock
#print axioms Caloric.Actual.intervalPastEmbed
#print axioms Caloric.Actual.pastIntervalHitEvent
#print axioms Caloric.Actual.pastIntervalHitEvent_measurable
#print axioms Caloric.Actual.pastIntervalHitEvent_iff_hit
#print axioms Caloric.Actual.actualHorizon
#print axioms Caloric.Actual.actualHorizon_pos
#print axioms Caloric.Actual.actualHorizon_small
#print axioms Caloric.Actual.actualHorizon_antitone
#print axioms Caloric.Actual.actualPositiveHit
#print axioms Caloric.Actual.actualImmediateReturn
#print axioms Caloric.Actual.actualPositiveHit_past
#print axioms Caloric.Actual.actualPositiveHit_measurable
#print axioms Caloric.Actual.actualImmediateReturn_past
#print axioms Caloric.Actual.actualImmediateReturn_inter
#print axioms Caloric.Actual.actualImmediateReturn_measurable
#print axioms Caloric.Actual.actualImmediateReturn_of_small_hits
#print axioms Caloric.Actual.actual_scaled_anchor_positive_hit
#print axioms Caloric.Actual.actualGoodScale
#print axioms Caloric.Actual.actualGoodScale_old_closed
#print axioms Caloric.Actual.anchorRad_add
#print axioms Caloric.Actual.actual_good_scale_positive_hit
#print axioms Caloric.Actual.actual_good_scales_immediate
#print axioms Caloric.Actual.onsetBad
#print axioms Caloric.Actual.badTimeStage
#print axioms Caloric.Actual.retainedOnsets
#print axioms Caloric.Actual.badTimeStage_antitone
#print axioms Caloric.Actual.retainedOnsets_cover
#print axioms Caloric.Actual.separated_real_bounded_finite
#print axioms Caloric.Actual.separated_onset_range
#print axioms Caloric.Actual.retainedOnsets_finite
#print axioms Caloric.Actual.newOnsetCandidates
#print axioms Caloric.Actual.newOnsetCandidates_card
#print axioms Caloric.Actual.retainedOnsets_succ_subset
#print axioms Caloric.Actual.retainedOnsets_succ_card
#print axioms Caloric.Actual.retainedOnsets_growth
#print axioms Caloric.Actual.actual_geometric_cover_dim
#print axioms Caloric.Actual.sourceGoodHorizon
#print axioms Caloric.Actual.source_anchorRad_sq
#print axioms Caloric.Actual.sourceGoodHorizon_antitone
#print axioms Caloric.Actual.sourceGoodHorizon_width
#print axioms Caloric.Actual.actualOrientedOnsets
#print axioms Caloric.Actual.actualOrientedTime
#print axioms Caloric.Actual.actual_oriented_onset_sep
#print axioms Caloric.Actual.actual_good_scale_iff_not_bad
#print axioms Caloric.Actual.allBadTimes
#print axioms Caloric.Actual.allBadTimes_stage
#print axioms Caloric.Actual.sourceRho_critical_power
#print axioms Caloric.Actual.sourceBadCarrier
#print axioms Caloric.Actual.actual_source_bad_plane_dim
#print axioms Caloric.Actual.heatKernel_continuousAt_pos
#print axioms Caloric.Actual.actualHeatDensity
#print axioms Caloric.Actual.actualHeatDensity_measurable
#print axioms Caloric.Actual.actualHeatDensity_tendsto
#print axioms Caloric.Actual.actualFreeHeat_fatou
#print axioms Caloric.Actual.actualFutureHitProb
#print axioms Caloric.Actual.actualFutureHitProb_measurable
#print axioms Caloric.Actual.actualFutureHitProb_le_one
#print axioms Caloric.Actual.actual_delayed_hit_density
#print axioms Caloric.Actual.actual_delayed_hit_le_exit
#print axioms Caloric.Actual.actualCompactLagHit
#print axioms Caloric.Actual.actualCompactLagHit_measurable
#print axioms Caloric.Actual.actualCompactLagHit_delayed_eq
#print axioms Caloric.Actual.actualRegular_has_early_test
#print axioms Caloric.Actual.alignedLag
#print axioms Caloric.Actual.alignedLag_continuous
#print axioms Caloric.Actual.alignedLag_at_start
#print axioms Caloric.Actual.alignedLag_clock
#print axioms Caloric.Actual.actual_regular_exit_liminf
#print axioms Caloric.Actual.trajectory_start_dist
#print axioms Caloric.Actual.actual_ball_no_exit_high
#print axioms Caloric.Actual.actual_regular_exit_ball_liminf
#print axioms Caloric.Actual.actual_regular_exit_ball_tendsto
#print axioms Caloric.Actual.actual_regular_boundary_test
#print axioms Caloric.Actual.actual_immediate_coordinate_lift
#print axioms Caloric.Actual.actual_immediate_local_transfer
#print axioms Caloric.Actual.actualBoundedTransverse
#print axioms Caloric.Actual.sourceGridDenom
#print axioms Caloric.Actual.actualTransverseGridIndex
#print axioms Caloric.Actual.actualTransverseGridPoint
#print axioms Caloric.Actual.sourceGridDenom_inv
#print axioms Caloric.Actual.actual_transverse_grid_cover
#print axioms Caloric.Actual.actual_transverse_grid_card
#print axioms Caloric.Actual.actualCoordinateMerge_lipschitz
