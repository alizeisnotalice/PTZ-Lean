import R407.ActualPaperImage
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
local instance traceTwoFact:Fact (1≤(2:ℝ)):=⟨by norm_num⟩

lemma actualHaarCoreMap_norm_two (q:FiniteCoreSimple (Γ:=Γ) D):
    ‖actualHaarCoreMap ρ D hD e he hdis q‖=‖coreSimpleTraceMap D hD 2 q‖:=
  actualHaarCoreVector_norm ρ D hD e he hdis q

lemma traceSimpleHaar_eq_of_trace_eq (q r:FiniteCoreSimple (Γ:=Γ) D)
    (h:coreSimpleTraceMap D hD 2 q=coreSimpleTraceMap D hD 2 r):
    actualHaarCoreMap ρ D hD e he hdis q=actualHaarCoreMap ρ D hD e he hdis r:=by
  have h1:=map_sub (actualHaarCoreMap ρ D hD e he hdis) q r
  have h2:=map_sub (coreSimpleTraceMap D hD 2) q r
  have heq:‖actualHaarCoreMap ρ D hD e he hdis q-actualHaarCoreMap ρ D hD e he hdis r‖=0:=calc
    _=‖actualHaarCoreMap ρ D hD e he hdis (q-r)‖:=congrArg norm h1.symm
    _=‖coreSimpleTraceMap D hD 2 (q-r)‖:=actualHaarCoreMap_norm_two D hD ρ hdis e he (q-r)
    _=‖coreSimpleTraceMap D hD 2 q-coreSimpleTraceMap D hD 2 r‖:=congrArg norm h2
    _=0:=by rw [h,sub_self,norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp heq)

lemma traceSimpleChoice_Haar_eq (x:TraceSimpleRange (Γ:=Γ) D hD 2)(q:FiniteCoreSimple (Γ:=Γ) D)
    (hq:coreSimpleTraceMap D hD 2 q=x.val):
    actualHaarCoreMap ρ D hD e he hdis (traceSimpleChoice D hD 2 x)=actualHaarCoreMap ρ D hD e he hdis q:=
  traceSimpleHaar_eq_of_trace_eq D hD ρ hdis e he _ _ ((traceSimpleChoice_spec D hD 2 x).trans hq.symm)

def traceSimpleHaarIsometry:TraceSimpleRange (Γ:=Γ) D hD 2→ₗᵢ[ℂ]HaarHilbert (actualHaar ρ) where
  toLinearMap:={
    toFun:=fun x=>actualHaarCoreMap ρ D hD e he hdis (traceSimpleChoice D hD 2 x)
    map_add':=by
      intro x y
      rw [traceSimpleChoice_Haar_eq D hD ρ hdis e he (x+y) (traceSimpleChoice D hD 2 x+traceSimpleChoice D hD 2 y) (by
        rw [map_add,traceSimpleChoice_spec,traceSimpleChoice_spec];rfl),map_add]
    map_smul':=by
      intro c x
      rw [traceSimpleChoice_Haar_eq D hD ρ hdis e he (c•x) (c•traceSimpleChoice D hD 2 x) (by
        rw [map_smul,traceSimpleChoice_spec];rfl),map_smul]
      rfl}
  norm_map' x:=by
    change ‖actualHaarCoreMap ρ D hD e he hdis (traceSimpleChoice D hD 2 x)‖=‖x.val‖
    rw [actualHaarCoreMap_norm_two,traceSimpleChoice_spec]

def actualTraceTwoCoreHaarL :ActualTraceLpCore (Γ:=Γ) D hD 2→L[ℂ]HaarHilbert (actualHaar ρ):=
  (traceSimpleHaarIsometry D hD ρ hdis e he).toContinuousLinearMap.extend (Submodule.subtypeL (TraceSimpleRange D hD 2))
    (traceSimpleRange_dense D hD 2).denseRange_val isUniformEmbedding_subtype_val.isUniformInducing

lemma actualTraceTwoCoreHaarL_on_simple (x:TraceSimpleRange (Γ:=Γ) D hD 2):
    actualTraceTwoCoreHaarL D hD ρ hdis e he x.val=traceSimpleHaarIsometry D hD ρ hdis e he x:=
  ContinuousLinearMap.extend_eq _ _ _ _ _

lemma actualTraceTwoCoreHaarL_norm (x:ActualTraceLpCore (Γ:=Γ) D hD 2):
    ‖actualTraceTwoCoreHaarL D hD ρ hdis e he x‖=‖x‖:=by
  refine (traceSimpleRange_dense D hD 2).denseRange_val.induction_on x ?_ ?_
  · exact isClosed_eq ((actualTraceTwoCoreHaarL D hD ρ hdis e he).continuous.norm) continuous_norm
  · intro a
    rw [actualTraceTwoCoreHaarL_on_simple,LinearIsometry.norm_map]
    rfl

def actualTraceTwoHaarL:ActualTraceLpCompletion (Γ:=Γ) D hD 2→L[ℂ]HaarHilbert (actualHaar ρ):=
  (actualTraceTwoCoreHaarL D hD ρ hdis e he).extend UniformSpace.Completion.toComplL
    UniformSpace.Completion.denseRange_coe (UniformSpace.Completion.isUniformInducing_coe (ActualTraceLpCore (Γ:=Γ) D hD 2))
lemma actualTraceTwoHaarL_on_core (x:ActualTraceLpCore (Γ:=Γ) D hD 2):
    actualTraceTwoHaarL D hD ρ hdis e he (x:ActualTraceLpCompletion D hD 2)=actualTraceTwoCoreHaarL D hD ρ hdis e he x:=
  ContinuousLinearMap.extend_eq _ _ _ _ _
lemma actualTraceTwoHaarL_norm (x:ActualTraceLpCompletion (Γ:=Γ) D hD 2):
    ‖actualTraceTwoHaarL D hD ρ hdis e he x‖=‖x‖:=by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq ((actualTraceTwoHaarL D hD ρ hdis e he).continuous.norm) continuous_norm
  · intro a
    rw [actualTraceTwoHaarL_on_core,actualTraceTwoCoreHaarL_norm,UniformSpace.Completion.norm_coe]

def actualTraceTwoHaarIso :ActualTraceLpCompletion (Γ:=Γ) D hD 2→ₗᵢ[ℂ]HaarHilbert (actualHaar ρ) where
  toLinearMap:=(actualTraceTwoHaarL D hD ρ hdis e he).toLinearMap
  norm_map':=actualTraceTwoHaarL_norm D hD ρ hdis e he

lemma actualTraceTwoHaarIso_on_simple (q:FiniteCoreSimple (Γ:=Γ) D):
    actualTraceTwoHaarIso D hD ρ hdis e he (actualTraceSimpleCompletionMap D hD 2 q)=actualHaarCoreMap ρ D hD e he hdis q:=by
  change actualTraceTwoHaarL D hD ρ hdis e he ((coreSimpleTraceMap D hD 2 q):ActualTraceLpCompletion (Γ:=Γ) D hD 2)=_
  rw [actualTraceTwoHaarL_on_core]
  exact (actualTraceTwoCoreHaarL_on_simple D hD ρ hdis e he ⟨coreSimpleTraceMap D hD 2 q,⟨q,rfl⟩⟩).trans
    (traceSimpleChoice_Haar_eq D hD ρ hdis e he _ q rfl)


end
end R407
