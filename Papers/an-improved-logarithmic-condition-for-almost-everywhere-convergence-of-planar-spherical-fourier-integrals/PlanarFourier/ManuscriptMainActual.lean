-- Literal original public v1 Theorem 1.1, using the genuine two
-- propositions and the actual finite stopping proof.
import PlanarFourier.OSTProp21Actual
import PlanarFourier.MainStopping
import PlanarFourier.AngularActualL2
namespace PlanarFourier
open MeasureTheory Set Filter R210.Actual
open scoped ENNReal Classical Topology
noncomputable section

/-- Original Theorem 1.1, with full mesh endpoints and exact logarithmic exponent. -/
theorem manuscriptThm11 : ManuscriptThm11:=
  manuscriptThm11_of_props manuscriptProp21_actual manuscriptProp31

end
end PlanarFourier

#print axioms PlanarFourier.manuscriptThm11
