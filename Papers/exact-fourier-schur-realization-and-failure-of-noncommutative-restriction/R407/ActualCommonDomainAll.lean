import R407.ActualTraceTwoCore
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (p:ℝ)[Fact (1≤p)]

omit [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ] in
private theorem continuous_range_closure_receiver {X Y:Type*}[TopologicalSpace Y]
    (P:X→Y)(L:Y→Y)(S:Set Y)(hS:IsClosed S)(hL:Continuous L)(h:∀q,L (P q)∈S)
    (z:Y)(hz:z∈closure (Set.range P)):L z∈S:=by
  have hs:Set.range P⊆L⁻¹' S:=by rintro _ ⟨q,rfl⟩;exact h q
  exact closure_minimal hs (hS.preimage hL) hz

/-- Bounded Fourier extension is precisely agreement on the complete
common graph, not an arbitrary choice on the sparse test vectors. -/
theorem actualFourierExtension_on_commonGraph (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}
    (hC:∀z,‖M z‖≤C)(T:ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hT:IsActualFourierExtension D hD ρ hdis e he p M hM hC T)
    (f:HaarHilbert (actualHaar ρ))(x:ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hfx:(f,x)∈actualCommonHaarTrace D hD ρ e he hdis p):
    (haarGeneralMul ρ M hM hC f,T x)∈actualCommonHaarTrace D hD ρ e he hdis p:=by
  let P:=actualHaarTraceSimplePair D hD ρ e he hdis p
  let R:=LinearMap.range P
  let L:=(haarGeneralMul ρ M hM hC).prodMap T
  let S:=actualCommonHaarTrace D hD ρ e he hdis p
  have hq (q:FiniteCoreSimple (Γ:=Γ) D):L (P q)∈S:=hT q
  have hClosed:IsClosed (↑S:Set (HaarHilbert (actualHaar ρ)×ActualTraceLpCompletion (Γ:=Γ) D hD p)):=Submodule.isClosed_topologicalClosure _
  exact continuous_range_closure_receiver P L S hClosed L.continuous hq (f,x) hfx


variable {K:Type*}[Group K][Fintype K][MeasurableSpace K][MeasurableSingletonClass K]
variable [TopologicalSpace K][DiscreteTopology K][BorelSpace K]

theorem ampActualFourierExtension_on_commonGraph (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}
    (hC:∀z,‖M z‖≤C)(T:ActualTraceLpCompletion (Γ:=Γ×K) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×K) D hD p)
    (hT:IsAmpActualFourierExtension D hD ρ hdis e he p M hM hC T)
    (f:AmpPhysicalHaar ρ K)(x:ActualTraceLpCompletion (Γ:=Γ×K) D hD p)
    (hfx:(f,x)∈ampActualCommonGraph D hD ρ hdis e he p):
    (ampPhysicalMul ρ M hM hC f,T x)∈ampActualCommonGraph D hD ρ hdis e he p:=by
  let P:=ampActualHaarTracePair (K:=K) D hD ρ hdis e he p
  let R:=LinearMap.range P
  let L:=(ampPhysicalMul (K:=K) ρ M hM hC).prodMap T
  let S:=ampActualCommonGraph (K:=K) D hD ρ hdis e he p
  have hq (q:FiniteCoreSimple (Γ:=Γ×K) D):L (P q)∈S:=hT q
  have hClosed:IsClosed (↑S:Set (AmpPhysicalHaar ρ K×ActualTraceLpCompletion (Γ:=Γ×K) D hD p)):=Submodule.isClosed_topologicalClosure _
  exact continuous_range_closure_receiver P L S hClosed L.continuous hq (f,x) hfx

end
end R407
