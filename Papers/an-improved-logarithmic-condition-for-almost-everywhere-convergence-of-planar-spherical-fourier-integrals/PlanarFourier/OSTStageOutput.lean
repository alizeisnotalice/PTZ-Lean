import PlanarFourier.OSTPacketPhysical
import PlanarFourier.OSTSameTimeFactors
namespace PlanarFourier.OST
open Set Finset MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section

def stageOutput {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)(x:ℝ):ℂ:=
  ∑ P∈S,c P*tilePhysical P x*tileJumpFactor P ξ a x

lemma stageOutput_measurable {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)
    (hξ:∀ i,Measurable (ξ i))(ha:∀ i,Measurable (a i)):
    Measurable (stageOutput S ξ a c):=by
  unfold stageOutput
  exact Finset.measurable_sum _ (fun P _=>(measurable_const.mul (tilePhysical_measurable P)).mul
    (tileJumpFactor_measurable P hξ ha))

lemma stageOutput_union {ρ:TreeClass}{N:ℕ}(S R:Finset (MultiTile ρ))(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)(hD:Disjoint S R)(x:ℝ):
    stageOutput (S∪R) ξ a c x=stageOutput S ξ a c x+stageOutput R ξ a c x:=by
  unfold stageOutput
  exact sum_union hD

end
end PlanarFourier.OST
