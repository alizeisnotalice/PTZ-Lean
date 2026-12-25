import R407.ActualSimpleBochnerDensity
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)]

def actualTraceCoreFieldL :ActualTraceLpCore (Γ:=Γ) D hD p→L[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D):=
  (traceSimpleIsometry D hD p).toContinuousLinearMap.extend (Submodule.subtypeL (TraceSimpleRange D hD p))
    (traceSimpleRange_dense D hD p).denseRange_val isUniformEmbedding_subtype_val.isUniformInducing

lemma actualTraceCoreFieldL_on_simple (x:TraceSimpleRange (Γ:=Γ) D hD p):
    actualTraceCoreFieldL D hD p x.val=traceSimpleIsometry D hD p x:=
  ContinuousLinearMap.extend_eq _ _ _ _ _

lemma actualTraceCoreFieldL_norm (x:ActualTraceLpCore (Γ:=Γ) D hD p):
    ‖actualTraceCoreFieldL D hD p x‖=‖x‖:=by
  refine (traceSimpleRange_dense D hD p).denseRange_val.induction_on x ?_ ?_
  · exact isClosed_eq ((actualTraceCoreFieldL D hD p).continuous.norm) continuous_norm
  · intro a
    rw [actualTraceCoreFieldL_on_simple,LinearIsometry.norm_map]
    rfl

def actualTraceCoreFieldIso :ActualTraceLpCore (Γ:=Γ) D hD p→ₗᵢ[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D) where
  toLinearMap:=(actualTraceCoreFieldL D hD p).toLinearMap
  norm_map':=actualTraceCoreFieldL_norm D hD p

def actualTraceCompletionFieldL :ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D):=
  (actualTraceCoreFieldL D hD p).extend UniformSpace.Completion.toComplL
    UniformSpace.Completion.denseRange_coe (UniformSpace.Completion.isUniformInducing_coe (ActualTraceLpCore (Γ:=Γ) D hD p))

lemma actualTraceCompletionFieldL_on_core (x:ActualTraceLpCore (Γ:=Γ) D hD p):
    actualTraceCompletionFieldL D hD p (x:ActualTraceLpCompletion D hD p)=actualTraceCoreFieldL D hD p x :=
  ContinuousLinearMap.extend_eq _ _ _ _ _

lemma actualTraceCompletionFieldL_norm (x:ActualTraceLpCompletion (Γ:=Γ) D hD p):
    ‖actualTraceCompletionFieldL D hD p x‖=‖x‖:=by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq ((actualTraceCompletionFieldL D hD p).continuous.norm) continuous_norm
  · intro a
    rw [actualTraceCompletionFieldL_on_core,actualTraceCoreFieldL_norm,UniformSpace.Completion.norm_coe]

def actualTraceCompletionFieldIso :ActualTraceLpCompletion (Γ:=Γ) D hD p→ₗᵢ[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D) where
  toLinearMap:=(actualTraceCompletionFieldL D hD p).toLinearMap
  norm_map':=actualTraceCompletionFieldL_norm D hD p

lemma actualTraceCompletionFieldIso_on_simple (q:FiniteCoreSimple (Γ:=Γ) D):
    actualTraceCompletionFieldIso D hD p ((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion D hD p)=coreSimpleFieldMap D p q:=by
  change actualTraceCompletionFieldL D hD p _=_
  rw [actualTraceCompletionFieldL_on_core]
  exact (actualTraceCoreFieldL_on_simple D hD p ⟨coreSimpleTraceMap D hD p q,⟨q,rfl⟩⟩).trans
    (traceSimpleIsometry_of_simple D hD p q)

lemma actualTraceCompletionFieldIso_surjective :Function.Surjective (actualTraceCompletionFieldIso (Γ:=Γ) D hD p):=by
  let f:=actualTraceCompletionFieldIso (Γ:=Γ) D hD p
  have hd:DenseRange f:=by
    apply (coreSimpleFieldMap_denseRange (Γ:=Γ) D p).mono
    rintro _ ⟨q,rfl⟩
    exact ⟨(coreSimpleTraceMap D hD p q:ActualTraceLpCompletion D hD p),actualTraceCompletionFieldIso_on_simple D hD p q⟩
  have hc:IsClosed (Set.range f):=f.isometry.isClosedEmbedding.isClosed_range
  intro y
  have hy:=hd y
  rwa [hc.closure_eq] at hy

/-- V6 Proposition 3.1 isometric Lp identification: the genuine
bounded trace-finite VN core completion is the actual Bochner Lp space
with values in the genuine Schatten normed completion, all 1≤p<∞.
It agrees on the literal finite matrix fields on both sides. -/
def actualTraceBochnerEquiv :ActualTraceLpCompletion (Γ:=Γ) D hD p≃ₗᵢ[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D):=
  LinearIsometryEquiv.ofSurjective (actualTraceCompletionFieldIso D hD p) (actualTraceCompletionFieldIso_surjective D hD p)

lemma actualTraceBochnerEquiv_on_simple (q:FiniteCoreSimple (Γ:=Γ) D):
    actualTraceBochnerEquiv D hD p ((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion D hD p)=coreSimpleFieldMap D p q:=
  actualTraceCompletionFieldIso_on_simple D hD p q

end
end R407
