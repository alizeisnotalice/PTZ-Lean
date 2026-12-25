import R248.ActualCubeEndpoint
import R248.ActualFullNorm

namespace R248.Actual
open MeasureTheory Real
open scoped ENNReal
noncomputable section

theorem cube_full_vector_sharp_upper {d:ℕ} (hd:0<d) (p:OscExponent):
    fullRieszVectorNorm hd .cube p≤ENNReal.ofReal (cubeUpperUniversal*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  have hc:0≤cubeUpperUniversal:=by
    unfold cubeUpperUniversal
    have H:=cubeExteriorUniversal_nonneg
    positivity
  exact full_vector_of_truncated_two_bound hd .cube p (mul_nonneg hc (Real.sqrt_nonneg _))
    (cube_truncated_vector_sharp_upper hd .two)

theorem cube_full_scalar_sharp_upper {d:ℕ} (hd:0<d) (p:OscExponent) (j:Fin d):
    fullRieszNorm hd .cube p j≤ENNReal.ofReal (cubeUpperUniversal*Real.sqrt (Real.log ((d:ℝ)+2))):=
  (full_scalar_le_vector hd .cube p j).trans (cube_full_vector_sharp_upper hd p)

end
end R248.Actual
