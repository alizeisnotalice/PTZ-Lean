import R407.ActualAmbientSchur
import R407.ActualEveryAmplification
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)] (m:Γ→ℂ)
variable (l:ℕ)[NeZero l]
local instance ampBochnerMeasurable : MeasurableSpace (AmpCyclic l) := ⊤
local instance ampBochnerSingleton : MeasurableSingletonClass (AmpCyclic l) := ⟨fun _=>trivial⟩
local instance ampBochnerTopology : TopologicalSpace (AmpCyclic l) := ⊥
local instance ampBochnerDiscrete : DiscreteTopology (AmpCyclic l) := ⟨rfl⟩
local instance ampBochnerBorel : BorelSpace (AmpCyclic l) := ⟨borel_eq_top_of_discrete.symm⟩

def amplifiedLabelSymbol : Γ×AmpCyclic l→ℂ:=fun z=>m z.1

/-- At every positive integer matrix level the actual unnormalized trace
completion in the genuine product-label Hilbert coordinates is isometric
to the corresponding full Bochner Schatten space. Finite cyclic labels
are just the literal permutation of `Fin l` already proved by
`ampCoordinateIso`, not an alteration of the trace or symbol. -/
def actualFullAmplifiedBochner :ActualTraceLpCompletion (Γ:=Γ×AmpCyclic l) D hD p
    ≃ₗᵢ[ℂ]ActualSchattenFieldLp (Γ:=Γ×AmpCyclic l) p (orbitDomainMeasure D):=
  actualTraceBochnerEquiv (Γ:=Γ×AmpCyclic l) D hD p

/-- The fully extended trace operator at this actual amplification level. -/
def actualAmplifiedAmbient {C:ℝ}(h:finiteLabelSchurBound (amplifiedLabelSymbol m l) p C):
    ActualTraceLpCompletion (Γ:=Γ×AmpCyclic l) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×AmpCyclic l) D hD p:=
  actualAmbientSchur D hD p (amplifiedLabelSymbol m l) h

theorem actualAmplifiedAmbient_norm_eq {C:ℝ}(h:finiteLabelSchurBound (amplifiedLabelSymbol m l) p C)
    (E:Set D)(hE:MeasurableSet E)(hE0:orbitDomainMeasure D E≠0)(hEf:orbitDomainMeasure D E≠∞):
    ‖actualAmplifiedAmbient D hD p m l h‖=‖completedSchur (amplifiedLabelSymbol m l) p h‖ :=
  actualAmbientSchur_norm_eq D hD p (amplifiedLabelSymbol m l) h E hE hE0 hEf

lemma amplifiedLabelSymbol_on_prod (t s:Γ)(i j:AmpCyclic l):
    amplifiedLabelSymbol m l ((t,i)*(s,j)⁻¹)=m (t*s⁻¹):=rfl

end
end R407
