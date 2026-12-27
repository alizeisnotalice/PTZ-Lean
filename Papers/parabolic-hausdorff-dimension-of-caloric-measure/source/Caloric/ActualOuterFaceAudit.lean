import Caloric.ActualBoundedStripGeometry
import Caloric.ActualBoundedStripRemainder
import Caloric.ActualBoundedStripCover
import Caloric.ActualNestedSurvival
import Caloric.ActualNestedCutCharge
import Caloric.ActualTimeStripCharge
import Caloric.ActualSourceOuterFaceForward
import Caloric.ActualSourceOuterFaceReflection
import Caloric.ActualBadScaleCoverInterface
import Caloric.ActualBadScaleProductDimension
import Caloric.ActualTimeCutDimension
import Caloric.ActualWindowFailureMarkov
import Caloric.ActualSourceTimeFaceImmediate
import Caloric.ActualImmediateAffineTransfer
import Caloric.ActualSourceSpatialImmediate
import Caloric.ActualEssentialBoundary

#print axioms Caloric.Actual.sourceStripBase
#print axioms Caloric.Actual.sourceStripWidth
#print axioms Caloric.Actual.sourceStripBase_bounds
#print axioms Caloric.Actual.sourceStripBase_mono
#print axioms Caloric.Actual.sourceStripBase_width
#print axioms Caloric.Actual.sourceStripWidth_pos
#print axioms Caloric.Actual.sourceStripWidth_le_one
#print axioms Caloric.Actual.sourceStripBase_tendsto
#print axioms Caloric.Actual.sourceStripLower
#print axioms Caloric.Actual.sourceStripUpper
#print axioms Caloric.Actual.sourceStripInterval_width
#print axioms Caloric.Actual.sourceStripInterval_noncentral
#print axioms Caloric.Actual.SourceStripIndex
#print axioms Caloric.Actual.sourceStripCoordinate
#print axioms Caloric.Actual.sourceStripCoordinate_continuous
#print axioms Caloric.Actual.sourceStripLength
#print axioms Caloric.Actual.sourceStripLength_pos
#print axioms Caloric.Actual.sourceStripAxis
#print axioms Caloric.Actual.sourceStripShift
#print axioms Caloric.Actual.sourceStripClosed
#print axioms Caloric.Actual.sourceStripOpen
#print axioms Caloric.Actual.sourceStripClosed_closed
#print axioms Caloric.Actual.sourceStripOpen_open
#print axioms Caloric.Actual.sourceStripOpen_sub_closed
#print axioms Caloric.Actual.sourceFullStripObstacle
#print axioms Caloric.Actual.sourceCutStripObstacle
#print axioms Caloric.Actual.sourceFullStripObstacle_closed
#print axioms Caloric.Actual.sourceCutStripObstacle_closed
#print axioms Caloric.Actual.sourceOpenBox
#print axioms Caloric.Actual.sourceOpenBox_open
#print axioms Caloric.Actual.sourceBoundedRemainder
#print axioms Caloric.Actual.sourceBoundedDomain
#print axioms Caloric.Actual.sourceBoundedRemainder_central
#print axioms Caloric.Actual.sourceOpenBox_inner_exhaust
#print axioms Caloric.Actual.sourceInnerBox_disjoint_tail
#print axioms Caloric.Actual.sourceStripTruncate
#print axioms Caloric.Actual.sourceFiniteCutUnion
#print axioms Caloric.Actual.sourceFiniteCutUnion_closed
#print axioms Caloric.Actual.sourceInnerBox_minus_finite
#print axioms Caloric.Actual.sourceBoundedRemainder_open
#print axioms Caloric.Actual.sourceBoundedDomain_open
#print axioms Caloric.Actual.sourceBoundedDomain_zero
#print axioms Caloric.Actual.sourceBoundedDomain_connected
#print axioms Caloric.Actual.sourceBoundedDomain_subset_box
#print axioms Caloric.Actual.sourceOuterFace
#print axioms Caloric.Actual.sourceOuterFace_measurable
#print axioms Caloric.Actual.actual_component_frontier_outside
#print axioms Caloric.Actual.sourceBox_closure_weak
#print axioms Caloric.Actual.sourceBoundedDomain_frontier_closed_cover
#print axioms Caloric.Actual.sourceTimeStripSeam
#print axioms Caloric.Actual.sourceTimeStripSeam_measurable
#print axioms Caloric.Actual.sourceSpatialStrip_seam_miss
#print axioms Caloric.Actual.sourceBoundedDomain_frontier_cover
#print axioms Caloric.Actual.actualPhysicalHitKernel_total_le_one
#print axioms Caloric.Actual.actualPhysicalHitKernel_outside_dirac
#print axioms Caloric.Actual.actualOpenCut
#print axioms Caloric.Actual.actualOpenCut_open
#print axioms Caloric.Actual.actualOpenCut_mono
#print axioms Caloric.Actual.actualOpenCut_frontier_coord
#print axioms Caloric.Actual.actualOpenCut_ae_coord
#print axioms Caloric.Actual.actual_cut_survival_step
#print axioms Caloric.Actual.actual_cut_survival_geometric
#print axioms Caloric.Actual.actual_cut_terminal_face_null
#print axioms Caloric.Actual.actual_cut_survival_of_good_event
#print axioms Caloric.Actual.actual_cut_survival_from_strip
#print axioms Caloric.Actual.actual_source_spatial_cut_charge
#print axioms Caloric.Actual.actual_source_time_strip_charge
#print axioms Caloric.Actual.sourceSignedCoordinate
#print axioms Caloric.Actual.sourceSignedCoordinate_continuous
#print axioms Caloric.Actual.sourceStripMid
#print axioms Caloric.Actual.sourceStripMid_bounds
#print axioms Caloric.Actual.sourceStripMid_mono
#print axioms Caloric.Actual.sourceStripMid_lt_one
#print axioms Caloric.Actual.sourceStripMid_tendsto
#print axioms Caloric.Actual.sourceBoundedDomain_active
#print axioms Caloric.Actual.sourceSpatialStrip_mid_active
#print axioms Caloric.Actual.actual_source_spatial_face_forward
#print axioms Caloric.Actual.actual_source_terminal_time_face_forward
#print axioms Caloric.Actual.actual_source_initial_time_face_forward
#print axioms Caloric.Actual.sourceMirrorStrip
#print axioms Caloric.Actual.sourceMirrorStrip_involutive
#print axioms Caloric.Actual.sourceMirrorStrip_length
#print axioms Caloric.Actual.sourceMirrorStrip_shift
#print axioms Caloric.Actual.sourceMirrorStrip_axis
#print axioms Caloric.Actual.sourceMirrorStrip_closed
#print axioms Caloric.Actual.sourceMirrorStrip_obstacle
#print axioms Caloric.Actual.sourceBoundedRemainder_timeReflect
#print axioms Caloric.Actual.sourceTimeReflectHomeomorph
#print axioms Caloric.Actual.sourceBoundedDomain_timeReflect
#print axioms Caloric.Actual.actual_source_all_outer_faces_forward
#print axioms Caloric.Actual.actual_source_all_outer_faces_both
#print axioms Caloric.Actual.actual_source_bad_plane_cover
#print axioms Caloric.Actual.sourceRho_product_power
#print axioms Caloric.Actual.actual_source_bad_product_dim
#print axioms Caloric.Actual.actual_source_bad_coordinate_dim
#print axioms Caloric.Actual.actual_source_bad_countable_dim
#print axioms Caloric.Actual.sourceRho_timecut_power
#print axioms Caloric.Actual.actual_source_timecut_product_dim
#print axioms Caloric.Actual.actual_source_timecuts_dim
#print axioms Caloric.Actual.actual_delayed_failure_past_budget
#print axioms Caloric.Actual.actualWindowFailureBefore
#print axioms Caloric.Actual.actualWindowFailureBefore_zero
#print axioms Caloric.Actual.actualWindowFailureBefore_succ
#print axioms Caloric.Actual.actualWindowFailureBefore_past
#print axioms Caloric.Actual.actual_window_failures_geometric
#print axioms Caloric.Actual.actual_source_time_inward_immediate
#print axioms Caloric.Actual.actual_immediate_path_transport
#print axioms Caloric.Actual.actual_immediate_translate
#print axioms Caloric.Actual.actual_immediate_reflect
#print axioms Caloric.Actual.actualParabolicNormalize_trajectory_both
#print axioms Caloric.Actual.actual_immediate_scale
#print axioms Caloric.Actual.actual_wiener_coordinate_negative_half
#print axioms Caloric.Actual.actual_spatial_face_immediate
#print axioms Caloric.Actual.actual_time_outward_immediate
#print axioms Caloric.Actual.actual_source_outer_face_immediate
#print axioms Caloric.Actual.bgPastSeen
#print axioms Caloric.Actual.bgFutureSeen
#print axioms Caloric.Actual.bgNormalBoundary
#print axioms Caloric.Actual.bgFutureApproach
#print axioms Caloric.Actual.bgSemiSingularBoundary
#print axioms Caloric.Actual.bgEssentialBoundary
#print axioms Caloric.Actual.bgSingularBoundary
#print axioms Caloric.Actual.bgPastSeen_open
#print axioms Caloric.Actual.bgFutureSeen_open
#print axioms Caloric.Actual.bgNormalBoundary_measurable
#print axioms Caloric.Actual.bgFutureApproach_measurable
#print axioms Caloric.Actual.bgEssentialBoundary_measurable
#print axioms Caloric.Actual.bgEssentialBoundary_of_future
#print axioms Caloric.Actual.actual_exit_future_approach
#print axioms Caloric.Actual.actual_caloric_essential_support
#print axioms Caloric.Actual.actual_immediate_normal_boundary
