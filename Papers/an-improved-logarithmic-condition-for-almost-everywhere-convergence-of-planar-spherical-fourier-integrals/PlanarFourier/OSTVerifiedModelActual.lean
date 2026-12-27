import PlanarFourier.OSTTreeL1
import PlanarFourier.OSTStrongActualModel

namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Actual unconditional separated finite packet model strong L² endpoint,
for all real r>2 and conjugate q, every finite actual separated multitile
collection, arbitrary measurable strict finite cutoff sequences and their
actual pointwise dual ℓ^q budgets, every genuine complex TimeL2 input.
There is no tree estimate premise: the actual single-tree theorem supplies
the exact interface. This is an intermediate model, not yet the continuum
Fourier variation theorem. -/
theorem OST_actual_separated_model_L2 (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),∀M:ℤ,
      separated S→(∀P∈S,P.bounded M)→
      ∀{N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→
      (∀x,StrictMono (fun i=>ξ i x))→(∀x,∑i:Fin N,‖a i x‖^q≤1)→
      ∀ f:TimeL2,
      (∫⁻ x,ENNReal.ofReal (‖actualModel S ξ a f x‖^2))≤ENNReal.ofReal (C^2)*timeEnergy volume f:=by
  have hTree:verifiedTreeL1Endpoint q r:=OST_tree_L1 q r hqr.symm hr
  exact OST_actual_separated_model_L2_of_tree q r hqr hr hTree

end
end PlanarFourier.OST

#print axioms PlanarFourier.OST.OST_tree_L1
#print axioms PlanarFourier.OST.OST_actual_separated_model_L2_of_tree
#print axioms PlanarFourier.OST.OST_actual_separated_model_L2
