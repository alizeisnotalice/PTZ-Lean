import R407.ActualTraceTwoCore
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
local instance traceTwoDomainFact:Fact (1≤(2:ℝ)):=⟨by norm_num⟩

variable (p:ℝ)[Fact (1≤p)]
/-- Every actual bounded operator in the true trace-Lp/L2 intersection
maps into the literal closed common Haar/trace-p domain. This is direct
joint approximation in its two real trace norms. -/
theorem actual_bounded_commonHaarTrace (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)
    (hpT:actualTraceMoment D hD p T≠∞)(h2T:actualTraceMoment D hD 2 T≠∞):
    (actualTraceTwoHaarIso D hD ρ hdis e he
        (@UniformSpace.Completion.coe' (ActualTraceLpCore (Γ:=Γ) D hD 2) _ ⟨T,hT,h2T⟩),
      (@UniformSpace.Completion.coe' (ActualTraceLpCore (Γ:=Γ) D hD p) _ ⟨T,hT,hpT⟩))
      ∈actualCommonHaarTrace D hD ρ e he hdis p:=by
  let T2:ActualTraceLpCore (Γ:=Γ) D hD 2:=⟨T,hT,h2T⟩
  let Tp:ActualTraceLpCore (Γ:=Γ) D hD p:=⟨T,hT,hpT⟩
  change (actualTraceTwoHaarIso D hD ρ hdis e he (T2:ActualTraceLpCompletion (Γ:=Γ) D hD 2),
      (Tp:ActualTraceLpCompletion (Γ:=Γ) D hD p))∈closure (↑(LinearMap.range (actualHaarTraceSimplePair D hD ρ e he hdis p)) :
        Set (HaarHilbert (actualHaar ρ)×ActualTraceLpCompletion (Γ:=Γ) D hD p))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q,hp,h2⟩:=actual_joint_simple_density D hD T hT p 2 (Fact.out:(1:ℝ)≤p) (by norm_num) hpT h2T hε
  refine ⟨actualHaarTraceSimplePair D hD ρ e he hdis p q,⟨q,rfl⟩,?_⟩
  rw [dist_eq_norm]
  change max ‖actualTraceTwoHaarIso D hD ρ hdis e he (T2:ActualTraceLpCompletion (Γ:=Γ) D hD 2)-
      actualHaarCoreMap ρ D hD e he hdis q‖ ‖(Tp:ActualTraceLpCompletion (Γ:=Γ) D hD p)-actualTraceSimpleCompletionMap D hD p q‖<ε
  apply max_lt_iff.mpr
  constructor
  · rw [←actualTraceTwoHaarIso_on_simple D hD ρ hdis e he q,←map_sub,LinearIsometry.norm_map]
    change ‖(T2:ActualTraceLpCompletion (Γ:=Γ) D hD 2)-((coreSimpleTraceMap D hD 2 q):ActualTraceLpCompletion (Γ:=Γ) D hD 2)‖<ε
    rw [←UniformSpace.Completion.coe_sub,UniformSpace.Completion.norm_coe]
    exact h2
  · change ‖(Tp:ActualTraceLpCompletion (Γ:=Γ) D hD p)-((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion (Γ:=Γ) D hD p)‖<ε
    rw [←UniformSpace.Completion.coe_sub,UniformSpace.Completion.norm_coe]
    exact hp

end
end R407
