import Caloric.ActualJWFinalPaddedStage
import Caloric.ActualJWStoppedEntropyActual
/-! Literal public 2612.02317v1 elliptic-gap corollary, no external
Jones--Wolff hypothesis. The genuine analytic finite stopped contour
entropy is proved by the imported actual theorem. -/
noncomputable section
namespace Caloric.Actual

theorem actual_literal_elliptic_gap_corollary :
    (bgAnalyticBourgainGap 1<1-1/26000∧
      (1-1/26000:ℝ)<harmonicGap 1∧harmonicGap 1=1)∧
    (bgAnalyticBourgainGap 2<1-1/26000∧
      (1-1/26000:ℝ)<harmonicGap 2∧harmonicGap 2=1):=
  actual_elliptic_gap_after_stopped_entropy jw_actual_stoppedEntropy

end Caloric.Actual

#print axioms Caloric.Actual.actual_literal_elliptic_gap_corollary

namespace Caloric.Actual
theorem actual_JonesWolff_connected_unconditional : JonesWolffConnectedBoundedBrownian :=
  jw_connected_bounded_brownian_of_normalized
    (jw_actual_normalized_dimension_after_entropy jw_actual_stoppedEntropy)
theorem actual_JonesWolff_bounded_unconditional : JonesWolffBoundedBrownian :=
  JonesWolff_bounded_of_connected actual_JonesWolff_connected_unconditional
end Caloric.Actual
#print axioms Caloric.Actual.actual_JonesWolff_connected_unconditional
#print axioms Caloric.Actual.actual_JonesWolff_bounded_unconditional
