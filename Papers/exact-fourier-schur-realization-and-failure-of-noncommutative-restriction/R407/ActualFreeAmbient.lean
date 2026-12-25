import R407.ActualGroupSmooth
import R407.GPPWPhaseSchur
import R407.ActualOverlapFinal
namespace R407
open MeasureTheory Matrix Set Filter Function
open scoped ENNReal Topology
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local instance freeTopo:TopologicalSpace FreeRankTwo:=⊥
local instance freeDiscrete:DiscreteTopology FreeRankTwo:=⟨rfl⟩
local instance freeMeas:MeasurableSpace FreeRankTwo:=⊤
local instance freeSingleton:MeasurableSingletonClass FreeRankTwo:=⟨fun _=>trivial⟩
local instance freeBorel:BorelSpace FreeRankTwo:=⟨borel_eq_top_of_discrete.symm⟩
local instance freeRepDiscrete:DiscreteTopology (Set.range (matRep realRankTwoEmbedding)):=explicit_rep_range_discrete
local instance freeCountable:Countable FreeRankTwo:=countable_of_matRep realRankTwoEmbedding realRankTwoEmbedding_injective

def freePaperRealizationDomain :PaperRealizationDomain realRankTwoEmbedding:=
  paperRealizationDomain realRankTwoEmbedding realRankTwoEmbedding_injective (by norm_num)

def actualFreePhysicalSymbol :RealMat 2×FreeRankTwo→ℂ:=fun z=>freePhaseSymbol Complex.I z.2
lemma actualFreePhysicalSymbol_norm (z:RealMat 2×FreeRankTwo):
    ‖actualFreePhysicalSymbol z‖=1:=norm_freePhaseSymbol Complex.I Complex.norm_I z.2
lemma actualFreePhysicalSymbol_measurable:Measurable actualFreePhysicalSymbol:=
  (measurable_of_countable (freePhaseSymbol Complex.I)).comp measurable_snd

def actualFreeGroupSymbol :ActualG realRankTwoEmbedding→ℂ:=
  actualFreePhysicalSymbol∘actualGCoords realRankTwoEmbedding
theorem actualFreeGroupSymbol_continuous:Continuous actualFreeGroupSymbol:=
  actual_continuous_constant_symbol realRankTwoEmbedding (freePhaseSymbol Complex.I)
lemma actualFreeGroupSymbol_norm (x:ActualG realRankTwoEmbedding):‖actualFreeGroupSymbol x‖=1:=
  actualFreePhysicalSymbol_norm (actualGCoords realRankTwoEmbedding x)
@[simp] theorem actualFreeGroupSymbol_restriction (g:FreeRankTwo):
    actualFreeGroupSymbol (actualZeroEmbedding realRankTwoEmbedding g)=freePhaseSymbol Complex.I g:=rfl

/-- The one literal fixed phase symbol, independently of p, is a
completely bounded actual ambient Fourier multiplier for every 1<p<∞.
The GPPW Schur half has been fully kernel-proved in this package;
the free-group Fourier unboundedness is a separate theorem. -/
theorem paperR407_free_ambient_cb (p:ℝ)(hp:1<p):
    letI:Fact (1≤p):=⟨hp.le⟩
    let Q:=freePaperRealizationDomain
    ∃ B:ℝ,actualFourierCbBudget Q.D Q.hD realRankTwoEmbedding Q.hdis Q.e Q.he p
      actualFreePhysicalSymbol actualFreePhysicalSymbol_measurable (fun z=>(actualFreePhysicalSymbol_norm z).le) B:=by
  intro Q
  letI:Fact (1≤p):=⟨hp.le⟩
  obtain ⟨B,hB⟩:=(actualSchurCbBounded_iff_paper p (freePhaseSymbol Complex.I)).mpr (gppw_actual_SchurCoreCbBounded p hp)
  exact ⟨B,actualSchurCbBudget_ambient Q.D Q.hD realRankTwoEmbedding Q.hdis Q.e Q.he p Q.hpos
    (freePhaseSymbol Complex.I) (fun g=>(norm_freePhaseSymbol Complex.I Complex.norm_I g).le) hB⟩

/-- Actual second-countable unimodular group, actual closed-discrete
embedded subgroup, continuous phase symbol, smooth Euclidean chart
operations, and the exact all-p ambient multiplier half of Cor.1.2. -/
theorem paperR407_free_geometry :
    Function.Injective realRankTwoEmbedding ∧ IsClosed (Set.range rankTwoRealCoordinates) ∧
    DiscreteTopology (Set.range (matRep realRankTwoEmbedding)) ∧
    (actualHaar realRankTwoEmbedding).IsMulLeftInvariant ∧ (actualHaar realRankTwoEmbedding).IsMulRightInvariant ∧
    IsClosed (Set.range (actualZeroEmbedding realRankTwoEmbedding)) ∧
    DiscreteTopology (Set.range (actualZeroEmbedding realRankTwoEmbedding)) ∧
    Continuous actualFreeGroupSymbol ∧ (∀x,‖actualFreeGroupSymbol x‖=1):=by
  exact ⟨realRankTwoEmbedding_injective,rankTwoRealCoordinates_closed,explicit_rep_range_discrete,
    (actualHaar_both_invariant realRankTwoEmbedding).1,(actualHaar_both_invariant realRankTwoEmbedding).2,
    actualZeroEmbedding_closed realRankTwoEmbedding,actualZeroEmbedding_discrete realRankTwoEmbedding,
    actualFreeGroupSymbol_continuous,actualFreeGroupSymbol_norm⟩

end
end R407
