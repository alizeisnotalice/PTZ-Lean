import PlanarFourier.OSTLemma22Actual
import PlanarFourier.VariationProp21
namespace PlanarFourier
noncomputable section

/-- Literal original Proposition 2.1, including independently varying finite
lists on every physical grid cell. The genuine Lemma 2.2 supplies the only
intermediate variation estimate. -/
theorem manuscriptProp21_actual : ManuscriptProp21:=
  manuscript_prop21_of_lemma22 manuscriptLemma22_actual

end
end PlanarFourier

#print axioms PlanarFourier.manuscriptLemma22_actual
#print axioms PlanarFourier.manuscriptProp21_actual
