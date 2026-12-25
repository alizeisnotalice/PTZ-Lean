import R407.ActualCbAttainment
import R407.ActualFreeAmbient
import R407.ActualTraceTwoSurjective
import R407.ActualTraceTwoHaar
import R407.ActualCommonDomainAll
import R407.ActualPhaseTwo
import R407.GPPWActualFourier
import R407.ActualOverlapFinal
namespace R407
open MeasureTheory Set Matrix Filter Function
open scoped ENNReal Topology
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local instance paperFreeTopo:TopologicalSpace FreeRankTwo:=⊥
local instance paperFreeDiscrete:DiscreteTopology FreeRankTwo:=⟨rfl⟩
local instance paperFreeMeas:MeasurableSpace FreeRankTwo:=⊤
local instance paperFreeSingleton:MeasurableSingletonClass FreeRankTwo:=⟨fun _=>trivial⟩
local instance paperFreeBorel:BorelSpace FreeRankTwo:=⟨borel_eq_top_of_discrete.symm⟩
local instance paperFreeRepDiscrete:DiscreteTopology (Set.range (matRep realRankTwoEmbedding)):=explicit_rep_range_discrete
local instance paperFreeCountable:Countable FreeRankTwo:=countable_of_matRep realRankTwoEmbedding realRankTwoEmbedding_injective

/-- R407 V6 Corollary 1.2: the one literal bounded continuous symbol
M(v,g)=i^(reduced-word-length g) is completely bounded on the true
ambient trace Lp space, every positive finite matrix amplification,
for every real 1<p<infinity with p≠2; its actual subgroup Fourier
action is unbounded already on the genuine finite group-algebra core.
The concrete determinant-one matrix embedding and exact Haar group law
are independently constructed. The GPPW phase separation is proved
inside this development, including all real p, rather than assumed. -/
theorem paperR407_failure (p:ℝ)(hp:1<p)(hp2:p≠2):
    letI:Fact (1≤p):=⟨hp.le⟩
    let Q:=freePaperRealizationDomain
    (∃ B:ℝ,actualFourierCbBudget Q.D Q.hD realRankTwoEmbedding Q.hdis Q.e Q.he p
      actualFreePhysicalSymbol actualFreePhysicalSymbol_measurable (fun z=>(actualFreePhysicalSymbol_norm z).le) B)
    ∧ FourierCoreUnbounded p (fun g=>actualFreeGroupSymbol (actualZeroEmbedding realRankTwoEmbedding g)):=by
  intro Q
  refine ⟨paperR407_free_ambient_cb p hp,?_⟩
  simpa only [actualFreeGroupSymbol_restriction] using gppw_actual_FourierCoreUnbounded p hp hp2

/-- The exceptional p=2 isometry on both sides, using actual trace
norms and genuine Haar-Plancherel identification. -/
theorem paperR407_phase_two :
    letI:Fact (1≤(2:ℝ)):=⟨by norm_num⟩
    let Q:=freePaperRealizationDomain
    (∃ (C:ℝ)(h:finiteLabelSchurBound (freePhaseSymbol Complex.I) 2 C),
      ∀ X:ActualTraceLpCompletion (Γ:=FreeRankTwo) Q.D Q.hD 2,
        ‖actualAmbientSchur Q.D Q.hD 2 (freePhaseSymbol Complex.I) h X‖=‖X‖)
    ∧ ∀ f:FreeRankTwo→₀ℂ,groupCoreLp 2 (fourierCoefficients (freePhaseSymbol Complex.I) f)=groupCoreLp 2 f:=by
  intro Q
  letI:Fact (1≤(2:ℝ)):=⟨by norm_num⟩
  obtain ⟨C,hC,h⟩:=gppw_actual_finiteLabelSchurBound 2 (by norm_num)
  refine ⟨⟨C,h,?_⟩,?_⟩
  · intro X
    exact actualAmbient_phase_two_isometry Q.D Q.hD realRankTwoEmbedding Q.hdis Q.e Q.he
      (freePhaseSymbol Complex.I) (norm_freePhaseSymbol Complex.I Complex.norm_I) h X
  · intro f
    exact fourier_groupCoreLp_two_isometric (freePhaseSymbol Complex.I) (norm_freePhaseSymbol Complex.I Complex.norm_I) f

end
end R407
