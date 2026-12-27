import PlanarFourier.OSTActualFinal
import PlanarFourier.VariationFlatReceiver
namespace PlanarFourier
noncomputable section

/-- Original Lemma 2.2, including the initial jump. The exact p=2
r-variation input is supplied by the actual finite model, Fourier-series
expansion, all-cutoff approximation and finite dualization. -/
theorem manuscriptLemma22_actual : ManuscriptLemma22:=
  manuscript_lemma22_of_OST OST.actualVariationCarleson

end
end PlanarFourier

#print axioms PlanarFourier.OST.actualVariationCarleson
#print axioms PlanarFourier.manuscriptLemma22_actual
