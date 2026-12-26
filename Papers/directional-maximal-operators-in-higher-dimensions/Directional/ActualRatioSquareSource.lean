import Directional.ActualRatioSquareRealization
namespace Directional
open MeasureTheory R324
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- The literal source inequality for every real p>1, with even the
Banach-space instance discharged by that numerical hypothesis. -/
theorem actual_ratio_square_source (n:ℕ){p:ℝ}(hp:1<p):
    letI : Fact (1≤ENNReal.ofReal p):=⟨by rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
    ∃ C:ℝ,0<C ∧∀(Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))(f:RatioLpInput n p),
      ((∫⁻ x,(∑j:J,‖actualRatioCoordinateOp Γ j.val hp f x‖ₑ^2)^(p/2))^(1/p)).toReal≤C*‖f‖:=by
  letI : Fact (1≤ENNReal.ofReal p):=⟨by rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  exact actual_literal_ratio_square_allLp n hp
end
end Directional
