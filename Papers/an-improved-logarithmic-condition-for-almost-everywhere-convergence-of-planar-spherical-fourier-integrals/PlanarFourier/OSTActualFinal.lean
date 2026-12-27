-- Integration draft. OSTStrongActualModel is supplied by the separately
-- audited partner; no completion claim until the actual combined kernel build.
import PlanarFourier.OSTActualVariationReceiver
import PlanarFourier.OSTVerifiedModelActual
namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Actual separated model from the proved tree estimate. The partner's
    stronger theorem has no minimum-time-scale input, and its energy is
    the genuine input L² integral. -/
theorem actualSeparatedModel (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r):
    ActualSeparatedModelL2 q r:=by
  obtain ⟨C,hC,H⟩:=OST_actual_separated_model_L2 q r hqr hr
  refine ⟨C,hC,?_⟩
  intro ρ N S M k hsep hbounded hk ξ a hξ ha hm hb f
  have HH:=H ρ S M hsep hbounded ξ a hξ ha hm hb f
  rw [timeL2_energy,←ENNReal.ofReal_mul (sq_nonneg C)] at HH
  exact HH

/-- The actual p=2 variational Carleson theorem for every r>2, with
    the genuinely proved full time-frequency model rather than an
    external theorem assumed as a premise. -/
theorem actualVariationCarleson : PlanarFourier.VariationCarlesonInput :=
  OST_variation_of_separated (fun r hr=>actualSeparatedModel (Real.conjExponent r) r
    ((Real.holderConjugate_iff_eq_conjExponent (by linarith:1<r)).mpr rfl) hr)

end
end PlanarFourier.OST

#print axioms PlanarFourier.OST.OST_actual_separated_model_L2
#print axioms PlanarFourier.OST.actualSeparatedModel
#print axioms PlanarFourier.OST.actualVariationCarleson
