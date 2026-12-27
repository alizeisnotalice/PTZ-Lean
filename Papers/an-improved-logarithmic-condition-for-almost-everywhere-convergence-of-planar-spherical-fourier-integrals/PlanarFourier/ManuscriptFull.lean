-- Final literal-public-v1 receiver draft. All inputs must be genuine
-- independently checked modules in the merged closure.
import PlanarFourier.ManuscriptMainActual
import PlanarFourier.VariationLemma23
import PlanarFourier.AngularActualL2
import PlanarFourier.LocalConvergence
import PlanarFourier.ApproxIdentity
import PlanarFourier.UnitActual
namespace PlanarFourier
open MeasureTheory Set Filter R210.Actual
open scoped ENNReal Classical Topology
noncomputable section

/-- Original Corollary 1.2, all real radii, both global and localized assumptions. -/
theorem manuscriptCor12 (f:ActualL2)
    (h:∃α:ℝ,0<α∧(GlobalLogCondition α f∨LocalLogCondition α f)):
    ∀ᵐx∂ (volume:Measure E),Tendsto (fun R:ℝ=>S f R x) atTop (𝓝 (f x)):=
  manuscriptCor12_of_thm11 manuscriptThm11 f h

/-- Literal local-cutoff formulation of Corollary 1.2 with every actual
compactly supported C∞ function, rather than a representative subtype. -/
theorem manuscriptCor12_smooth (f:ActualL2)
    (h:∃α:ℝ,0<α∧(GlobalLogCondition α f∨LocalSmoothLogCondition α f)):
    ∀ᵐx∂ (volume:Measure E),Tendsto (fun R:ℝ=>S f R x) atTop (𝓝 (f x)):=by
  obtain ⟨α,hα,hl|hl⟩:=h
  · exact manuscriptCor12 f ⟨α,hα,Or.inl hl⟩
  · exact manuscriptCor12 f ⟨α,hα,Or.inr ((localLogCondition_iff_smooth α f).mpr hl)⟩

end
end PlanarFourier

#print axioms PlanarFourier.OST.actualVariationCarleson
#print axioms PlanarFourier.manuscriptLemma22_actual
#print axioms PlanarFourier.manuscript_lemma23
#print axioms PlanarFourier.manuscriptProp21_actual
#print axioms PlanarFourier.manuscriptProp31
#print axioms PlanarFourier.lemma51_dyadic_ae
#print axioms PlanarFourier.lemma52_unit_intervals
#print axioms PlanarFourier.actualUnitEnergy_literal
#print axioms PlanarFourier.globalCor12_of_thm11
#print axioms PlanarFourier.manuscriptThm11
#print axioms PlanarFourier.manuscriptCor12
#print axioms PlanarFourier.localLogCondition_iff_smooth
#print axioms PlanarFourier.manuscriptCor12_smooth
