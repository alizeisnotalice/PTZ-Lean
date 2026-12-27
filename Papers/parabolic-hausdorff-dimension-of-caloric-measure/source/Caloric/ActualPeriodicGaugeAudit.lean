import Caloric.ActualCountableObstacleExit
import Caloric.ActualBlockTranslation
import Caloric.ActualPeriodicBlockGeometry
import Caloric.ActualPeriodicGaugeTransfer
import Caloric.ActualSourceGauge
import Caloric.ActualSourceGaugeDimension
import Caloric.ActualCoordinateLiftGeometry
import Caloric.ActualCoordinateLiftHit
import Caloric.ActualCoordinateGaugeLift
import Caloric.ActualPeriodicCoordinateGauge
import Caloric.ActualCoordinateHeatLift

#print axioms Caloric.Actual.finiteExitTarget
#print axioms Caloric.Actual.caloricMeasure_finiteExitTarget
#print axioms Caloric.Actual.finiteExitTarget_iUnion_subset
#print axioms Caloric.Actual.actual_countable_obstacle_exit_le
#print axioms Caloric.Actual.actual_countable_obstacle_null
#print axioms Caloric.Actual.actual_countable_obstacle_null_from_exterior
#print axioms Caloric.Actual.actualBlockTranslate
#print axioms Caloric.Actual.actualBlockTranslate_continuous
#print axioms Caloric.Actual.actualBlockTranslate_inverse
#print axioms Caloric.Actual.actualBlockTranslate_inverse'
#print axioms Caloric.Actual.actualBlockTranslate_isometry
#print axioms Caloric.Actual.actualBlockReflect_isometry
#print axioms Caloric.Actual.actualBlockTranslate_image
#print axioms Caloric.Actual.actualBlockTranslate_trajectory
#print axioms Caloric.Actual.actualBlockTranslate_exitTime
#print axioms Caloric.Actual.actualBlockTranslate_caloric
#print axioms Caloric.Actual.actualBlockTranslate_obstacle_caloric
#print axioms Caloric.Actual.ActualPeriodicIndex
#print axioms Caloric.Actual.actualPeriodicBase
#print axioms Caloric.Actual.actualPeriodicTranslation
#print axioms Caloric.Actual.actualPeriodicCopy
#print axioms Caloric.Actual.actualPeriodicObstacle
#print axioms Caloric.Actual.actualPeriodicObstacle_eq
#print axioms Caloric.Actual.actualPeriodicBase_compact
#print axioms Caloric.Actual.actualPeriodicCopy_compact
#print axioms Caloric.Actual.actualPeriodicBase_bounds
#print axioms Caloric.Actual.actualPeriodicCopy_locallyFinite
#print axioms Caloric.Actual.actualPeriodicObstacle_closed
#print axioms Caloric.Actual.actualPeriodicObstacle_timeReflect
#print axioms Caloric.Actual.actualGaugeHausdorff
#print axioms Caloric.Actual.actualGaugeHausdorff_isometry_image
#print axioms Caloric.Actual.actualGaugeHausdorff_isometry_preimage
#print axioms Caloric.Actual.actualGauge_map_preserves_ac
#print axioms Caloric.Actual.actualPeriodicBase_caloric_ac
#print axioms Caloric.Actual.actualPeriodicCopy_caloric_ac
#print axioms Caloric.Actual.actualPeriodicObstacle_caloric_ac
#print axioms Caloric.Actual.sourceGaugeReal
#print axioms Caloric.Actual.sourceGaugeCost
#print axioms Caloric.Actual.sourceGaugeHausdorff
#print axioms Caloric.Actual.sourceGaugeCost_ofReal
#print axioms Caloric.Actual.sourceGaugeReal_nonneg
#print axioms Caloric.Actual.sourceGaugeReal_scale_le
#print axioms Caloric.Actual.sourceGaugeReal_double_le
#print axioms Caloric.Actual.sourceGaugeReal_small_power
#print axioms Caloric.Actual.sourceGaugeReal_tendsto_zero
#print axioms Caloric.Actual.actualSourceGauge_ball_domination
#print axioms Caloric.Actual.actualSourceGauge_ball_ac
#print axioms Caloric.Actual.actualGauge_dilation_comap_le
#print axioms Caloric.Actual.sourceGaugeCost_dilation_bound
#print axioms Caloric.Actual.actualSourceGauge_dilation_image_null
#print axioms Caloric.Actual.sourceGaugeCost_small_power
#print axioms Caloric.Actual.actualSourceGauge_power_ac
#print axioms Caloric.Actual.actualSourceGauge_lower_dimension
#print axioms Caloric.Actual.actualCoordinateProject
#print axioms Caloric.Actual.actualCoordinateDrop
#print axioms Caloric.Actual.actualCoordinateMerge
#print axioms Caloric.Actual.actualCoordinateProject_continuous
#print axioms Caloric.Actual.actualCoordinateDrop_continuous
#print axioms Caloric.Actual.actualCoordinateMerge_continuous
#print axioms Caloric.Actual.actualCoordinateProject_merge
#print axioms Caloric.Actual.actualCoordinateDrop_merge
#print axioms Caloric.Actual.actualCoordinateMerge_split
#print axioms Caloric.Actual.actualSinglePath
#print axioms Caloric.Actual.actualSinglePath_measurable
#print axioms Caloric.Actual.actualSinglePath_wiener_map
#print axioms Caloric.Actual.actualSplitPath
#print axioms Caloric.Actual.actualSplitPath_measurable
#print axioms Caloric.Actual.actualSplitPath_wiener_map
#print axioms Caloric.Actual.actualCoordinateProject_trajectory
#print axioms Caloric.Actual.actualCoordinateDrop_trajectory
#print axioms Caloric.Actual.actualCoordinate_exitTime
#print axioms Caloric.Actual.actualCoordinate_exitPoint
#print axioms Caloric.Actual.actualCoordinateLiftMeasure
#print axioms Caloric.Actual.actualCoordinateLift_caloric_ac
#print axioms Caloric.Actual.actualCoordinate_hitBy_eq
#print axioms Caloric.Actual.actualCoordinateProject_dist_le
#print axioms Caloric.Actual.actualTransverseBox
#print axioms Caloric.Actual.actualTransverseBox_measurable
#print axioms Caloric.Actual.actualTransverseBox_volume
#print axioms Caloric.Actual.actualCoordinateMerge_ball_subset
#print axioms Caloric.Actual.actualCoordinateLift_ball_le
#print axioms Caloric.Actual.sourceGaugeReal_product
#print axioms Caloric.Actual.actualCoordinateLift_gauge_ac
#print axioms Caloric.Actual.actualCoordinateLift_exhausted_gauge_ac
#print axioms Caloric.Actual.actualGauge_exhaustion_ac
#print axioms Caloric.Actual.actualCoordinateLift_caloric_exhausted_gauge
#print axioms Caloric.Actual.actualGauge_map_ball_bound
#print axioms Caloric.Actual.actualGauge_map_ac_of_ac
#print axioms Caloric.Actual.actualPeriodicCopyMap
#print axioms Caloric.Actual.actualPeriodicCopyMap_image
#print axioms Caloric.Actual.actualPeriodicCopyMap_isometry
#print axioms Caloric.Actual.actualPeriodicCopyMap_surjective
#print axioms Caloric.Actual.actualPeriodicCopy_reference_transport
#print axioms Caloric.Actual.actualPeriodicCoordinate_caloric_gauge
#print axioms Caloric.Actual.actualCoordinateHeatWeight
#print axioms Caloric.Actual.actualCoordinateHeatWeight_measurable
#print axioms Caloric.Actual.actualCoordinateHeatLift
#print axioms Caloric.Actual.actualCoordinateHeatLift_mono
#print axioms Caloric.Actual.actualCoordinateHeatLift_ac
#print axioms Caloric.Actual.actualCoordinate_abs_elapsed
#print axioms Caloric.Actual.actualCoordinateHeatLift_eq_caloric
#print axioms Caloric.Actual.actualCoordinateHeatLift_mass
