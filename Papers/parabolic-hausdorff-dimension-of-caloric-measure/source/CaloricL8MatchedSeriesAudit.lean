import Caloric.ActualOrderedStaticPieces
import Caloric.ActualCanonicalAlignment
import Caloric.ActualCanonicalSideLaw
import Caloric.ActualCanonicalSideComparison
import Caloric.ActualCanonicalFullComparison
import Caloric.ActualCantorStaticAttemptTV
import Caloric.ActualRenewalAttemptKernel
import Caloric.ActualRenewalAttemptMark
import Caloric.ActualMatchedRenewalKernels
import Caloric.ActualMatchedRenewalProjection
import Caloric.ActualMatchedRenewalSupport
import Caloric.ActualMatchedRenewalSeries

/-! Direct named standard-axiom audit of actual static marked comparison and true matched physical renewal series. -/
#print axioms Caloric.Actual.ActualOrderedContactArray.hull
#print axioms Caloric.Actual.ActualOrderedContactArray.gap
#print axioms Caloric.Actual.ActualOrderedContactArray.gap_measurable
#print axioms Caloric.Actual.ActualOrderedContactArray.gap_disjoint
#print axioms Caloric.Actual.ActualOrderedContactArray.min_bound
#print axioms Caloric.Actual.ActualOrderedContactArray.max_bound
#print axioms Caloric.Actual.ActualOrderedContactArray.between_not_mem
#print axioms Caloric.Actual.ActualOrderedContactArray.gapLaw
#print axioms Caloric.Actual.ActualOrderedContactArray.hullResidual
#print axioms Caloric.Actual.ActualOrderedContactArray.hullResidual_mass
#print axioms Caloric.Actual.ActualOrderedContactArray.actual_array_gap_bind
#print axioms Caloric.Actual.ActualOrderedContactArray.actual_array_marked_output
#print axioms Caloric.Actual.actualOrderedCompactArray
#print axioms Caloric.Actual.actualOrderedPointArray
#print axioms Caloric.Actual.canonicalAlignmentDomain
#print axioms Caloric.Actual.canonicalAlignmentActive
#print axioms Caloric.Actual.canonicalAlignmentDiscard
#print axioms Caloric.Actual.canonicalAlignmentShift
#print axioms Caloric.Actual.canonicalAlignmentBands
#print axioms Caloric.Actual.canonicalAlignmentDomain_measurable
#print axioms Caloric.Actual.canonicalAlignmentActive_measurable
#print axioms Caloric.Actual.canonicalAlignmentDiscard_measurable
#print axioms Caloric.Actual.canonicalAlignmentDomain_sub_active
#print axioms Caloric.Actual.canonicalAlignmentActive_sub_gap
#print axioms Caloric.Actual.canonicalAlignmentDomain_disjoint
#print axioms Caloric.Actual.canonicalAlignmentDiscard_disjoint
#print axioms Caloric.Actual.canonicalAlignmentDiscard_sub_bands
#print axioms Caloric.Actual.canonicalAlignmentShift_bound
#print axioms Caloric.Actual.canonicalAlignmentDiscard_mass_sum
#print axioms Caloric.Actual.canonicalAlignmentDomain_mass_sum
#print axioms Caloric.Actual.canonicalCompactActive
#print axioms Caloric.Actual.canonicalCompactActive_measurable
#print axioms Caloric.Actual.canonicalCompactActive_sub_gap
#print axioms Caloric.Actual.canonicalCompactActive_disjoint
#print axioms Caloric.Actual.canonicalCompactActive_mass_sum
#print axioms Caloric.Actual.canonicalCompactSide
#print axioms Caloric.Actual.canonicalPointSide
#print axioms Caloric.Actual.canonicalPointSide_mass_le
#print axioms Caloric.Actual.canonicalPointSide_split
#print axioms Caloric.Actual.canonicalCompactActive_translate
#print axioms Caloric.Actual.canonicalCompactActive_Gaussian_aligned
#print axioms Caloric.Actual.canonicalAligned_Gaussian_mass_eq
#print axioms Caloric.Actual.actual_canonical_gap_ratio
#print axioms Caloric.Actual.actual_canonical_side_common_tv
#print axioms Caloric.Actual.actual_canonical_side_common_sum
#print axioms Caloric.Actual.actual_compact_array_gap_sides
#print axioms Caloric.Actual.actual_point_array_gap_sides
#print axioms Caloric.Actual.actual_canonical_hull_sub_bands
#print axioms Caloric.Actual.actual_point_hull_sub_bands
#print axioms Caloric.Actual.actual_tv_add_excess
#print axioms Caloric.Actual.actual_canonical_full_tv
#print axioms Caloric.Actual.actual_canonical_full_constant
#print axioms Caloric.Actual.actualCanonicalPoint
#print axioms Caloric.Actual.actualCanonicalPointArray
#print axioms Caloric.Actual.actualCanonicalPointArray_closed
#print axioms Caloric.Actual.actualCanonicalPoint_coord
#print axioms Caloric.Actual.actualCanonicalPoint_mem
#print axioms Caloric.Actual.actual_ordered_pointCarrier_eq
#print axioms Caloric.Actual.actual_canonical_band_mass
#print axioms Caloric.Actual.actual_cantor_static_attempt_tv
#print axioms Caloric.Actual.actual_renewalStateStatic_finite
#print axioms Caloric.Actual.actualRenewalAttemptKernel
#print axioms Caloric.Actual.actualRenewalAttemptKernel_apply
#print axioms Caloric.Actual.actualRenewalAttemptKernel_ae_C
#print axioms Caloric.Actual.actualRenewalAttemptKernel_continue
#print axioms Caloric.Actual.actualRenewalAttemptKernel_terminal
#print axioms Caloric.Actual.actualAttemptMark
#print axioms Caloric.Actual.actualAttemptMark_measurable
#print axioms Caloric.Actual.actualAttemptMarkedLocation
#print axioms Caloric.Actual.actualAttemptMarkedLocation_measurable
#print axioms Caloric.Actual.actualMarkTranslate
#print axioms Caloric.Actual.actualMarkTranslate_measurable
#print axioms Caloric.Actual.actual_attempt_mark_closure
#print axioms Caloric.Actual.actual_cantor_attempt_mark_tv
#print axioms Caloric.Actual.matchedRenewalLeft
#print axioms Caloric.Actual.matchedRenewalRight
#print axioms Caloric.Actual.matchedRenewalLeft_measurable
#print axioms Caloric.Actual.matchedRenewalRight_measurable
#print axioms Caloric.Actual.matchedRecordState
#print axioms Caloric.Actual.matchedRecordState_measurable
#print axioms Caloric.Actual.matchedRenewalValid
#print axioms Caloric.Actual.matchedRenewalValid_measurable
#print axioms Caloric.Actual.actualMatchedAttemptLeft
#print axioms Caloric.Actual.actualMatchedAttemptRight
#print axioms Caloric.Actual.actualMatchedAttempt
#print axioms Caloric.Actual.actualMatchedAttemptLeft_fst
#print axioms Caloric.Actual.actualMatchedAttemptRight_fst
#print axioms Caloric.Actual.matchedRecordOpen
#print axioms Caloric.Actual.matchedRecordOpen_measurable
#print axioms Caloric.Actual.actualMatchedRetryEvent
#print axioms Caloric.Actual.actualMatchedTerminalEvent
#print axioms Caloric.Actual.actualMatchedRetry
#print axioms Caloric.Actual.actualMatchedTerminal
#print axioms Caloric.Actual.actualMatchedRetry_at_valid
#print axioms Caloric.Actual.actualMatchedRetry_at_invalid
#print axioms Caloric.Actual.actualMatchedTerminal_at_valid
#print axioms Caloric.Actual.actualMatchedTerminal_at_invalid
#print axioms Caloric.Actual.actual_matched_attempt_mass_loss
#print axioms Caloric.Actual.matchedRecordLeft
#print axioms Caloric.Actual.matchedRecordRight
#print axioms Caloric.Actual.matchedRecordLeft_measurable
#print axioms Caloric.Actual.matchedRecordRight_measurable
#print axioms Caloric.Actual.actualUnlabelState
#print axioms Caloric.Actual.actualUnlabelState_measurable
#print axioms Caloric.Actual.actualAttemptLeft_project
#print axioms Caloric.Actual.actualAttemptRight_project
#print axioms Caloric.Actual.actual_map_restrict_domination
#print axioms Caloric.Actual.actual_matched_full_left
#print axioms Caloric.Actual.actual_matched_full_right
#print axioms Caloric.Actual.actual_matched_retry_left
#print axioms Caloric.Actual.actual_matched_retry_right
#print axioms Caloric.Actual.actualMarkedTerminalKernel
#print axioms Caloric.Actual.actual_matched_terminal_left
#print axioms Caloric.Actual.actual_matched_terminal_right
#print axioms Caloric.Actual.actualAttemptValidMark
#print axioms Caloric.Actual.actualAttemptValidMark_measurable
#print axioms Caloric.Actual.actualAttemptLeft_support
#print axioms Caloric.Actual.actualAttemptRight_support
#print axioms Caloric.Actual.actualMatchedAttempt_support
#print axioms Caloric.Actual.actualMatchedRetry_support
#print axioms Caloric.Actual.actualMatchedRetry_iterate_support
#print axioms Caloric.Actual.actualMatchedRetry_decay
#print axioms Caloric.Actual.actualMatched_attempt_total_mass
#print axioms Caloric.Actual.actual_pointOutput_dirac
#print axioms Caloric.Actual.actual_open_pointOutput_series
#print axioms Caloric.Actual.actual_open_markedOutput_series
#print axioms Caloric.Actual.actual_pointOutput_mass_le
#print axioms Caloric.Actual.actual_matched_physical_output_tv
