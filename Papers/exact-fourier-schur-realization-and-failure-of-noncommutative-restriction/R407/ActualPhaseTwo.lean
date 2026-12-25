import R407.ActualTraceTwoCore
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2600000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
local instance traceTwoPhaseFact:Fact (1≤(2:ℝ)):=⟨by norm_num⟩

/-- Actual physical Haar intertwining of the true trace-two extension,
every vector, obtained by dense approximation rather than a postulate. -/
theorem traceTwoHaar_ambient_intertwine (m:Γ→ℂ){C C':ℝ}(hm:∀g,‖m g‖≤C')(h:finiteLabelSchurBound m 2 C)
    (X:ActualTraceLpCompletion (Γ:=Γ) D hD 2):
    actualTraceTwoHaarIso D hD ρ hdis e he (actualAmbientSchur D hD 2 m h X)=
      haarLabelMul ρ m hm (actualTraceTwoHaarIso D hD ρ hdis e he X):=by
  let J:=actualTraceTwoHaarIso D hD ρ hdis e he
  let T:=actualAmbientSchur D hD 2 m h
  let L:=haarLabelMul ρ m hm
  change J (T X)=L (J X)
  refine (actualTraceSimpleCompletionMap_denseRange D hD 2).induction_on X
    (isClosed_eq (J.continuous.comp T.continuous) (L.continuous.comp J.continuous)) ?_
  intro q
  have hT:T (actualTraceSimpleCompletionMap D hD 2 q)=actualTraceSimpleCompletionMap D hD 2 (sparseSchurSimple D m q):=
    actualAmbientSchur_on_simple D hD 2 m h q
  rw [hT]
  unfold J L
  rw [actualTraceTwoHaarIso_on_simple,actualTraceTwoHaarIso_on_simple]
  exact (actualHaarCoreMap_schur ρ D hD e he hdis m hm q).symm

include ρ hdis e he in
/-- At p=2 every modulus-one phase is isometric in the actual ambient
trace completion, as in V6 Section 5. -/
theorem actualAmbient_phase_two_isometry (m:Γ→ℂ)(hm:∀g,‖m g‖=1){C:ℝ}(h:finiteLabelSchurBound m 2 C)
    (X:ActualTraceLpCompletion (Γ:=Γ) D hD 2):
    ‖actualAmbientSchur D hD 2 m h X‖=‖X‖:=by
  let J:=actualTraceTwoHaarIso D hD ρ hdis e he
  calc
    _=‖J (actualAmbientSchur D hD 2 m h X)‖:=(J.norm_map _).symm
    _=‖haarLabelMul ρ m (fun g=>(hm g).le) (J X)‖:=congrArg norm (traceTwoHaar_ambient_intertwine D hD ρ hdis e he m (fun g=>(hm g).le) h X)
    _=‖J X‖:=haarLabelMul_phase_isometry ρ m hm (J X)
    _=‖X‖:=J.norm_map X

end
end R407
