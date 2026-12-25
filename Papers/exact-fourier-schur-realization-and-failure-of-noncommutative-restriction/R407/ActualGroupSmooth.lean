import R407.ActualPaperImage
import Mathlib.Analysis.Calculus.ContDiff.Basic
namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal Topology
noncomputable section
open Classical
set_option maxHeartbeats 2700000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}[TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)

def actualMatrixActionCLM (g:Γ):RealMat d→L[ℝ]RealMat d where
  toLinearMap:={
    toFun:=matrixAction ρ g
    map_add':=by intro x y;change alphaAct (ρ g) (x+y)=alphaAct (ρ g) x+alphaAct (ρ g) y;exact Matrix.mul_add _ _ _
    map_smul':=by intro r x;exact matrixAction_smul ρ g r x}
  cont:=matrixAction_cont ρ g

/-- Smooth coordinate operations on every actual open Euclidean
discrete-label component. The ambient dimension is d². -/
theorem actual_group_smooth_coordinates (g:Γ):
    ContDiff ℝ ⊤ (fun v:RealMat d×RealMat d=>v.1+matrixAction ρ g v.2) ∧
    ContDiff ℝ ⊤ (fun v:RealMat d=>-matrixAction ρ g⁻¹ v):=by
  refine ⟨?_,?_⟩
  · exact contDiff_fst.add ((actualMatrixActionCLM ρ g).contDiff.comp contDiff_snd)
  · exact ((actualMatrixActionCLM ρ g⁻¹).contDiff).neg

def actualGroupFiber (g:Γ):Set (ActualG ρ):={x|(actualGCoords ρ x).2=g}
lemma actualGroupFiber_open (g:Γ):IsOpen (actualGroupFiber ρ g):=
  (isOpen_discrete {g}).preimage (actualGHomeo ρ).continuous.snd

/-- Each open component of the actual semidirect product has an explicit
global Euclidean chart; transitions on overlapping components are
identity. Thus the above smooth formulas are genuine Lie charts. -/
def actualGroupFiberChart (g:Γ):actualGroupFiber ρ g≃ₜRealMat d where
  toEquiv:={
    toFun:=fun x=>(actualGCoords ρ x.val).1
    invFun:=fun v=>⟨actualGPair ρ v g,rfl⟩
    left_inv:=by intro x;apply Subtype.ext;apply (actualGCoords ρ).injective;exact Prod.ext rfl x.property.symm
    right_inv:=fun v=>rfl}
  continuous_toFun:=(actualGHomeo ρ).continuous.fst.comp continuous_subtype_val
  continuous_invFun:=by
    apply Continuous.subtype_mk
    exact (actualGHomeo ρ).symm.continuous.comp (continuous_id.prodMk continuous_const)

def actualZeroEmbedding :Γ→*ActualG ρ where
  toFun g:=actualGPair ρ 0 g
  map_one':=rfl
  map_mul' g h:=by rw [actualG_mul];change actualGPair ρ 0 (g*h)=actualGPair ρ (0+matrixAction ρ g 0) (g*h);rw [show matrixAction ρ g 0=0 from (actualMatrixActionCLM ρ g).map_zero,add_zero]

theorem actualZeroEmbedding_closed :IsClosed (Set.range (actualZeroEmbedding ρ)):=by
  have h:Set.range (actualZeroEmbedding ρ)={x|(actualGCoords ρ x).1=0}:=by
    ext x
    constructor
    · rintro ⟨g,rfl⟩;rfl
    · intro hx
      refine ⟨(actualGCoords ρ x).2,?_⟩
      apply (actualGCoords ρ).injective
      exact Prod.ext hx.symm rfl
  rw [h]
  exact isClosed_eq (actualGHomeo ρ).continuous.fst continuous_const

def actualZeroEmbeddingHomeo :Γ≃ₜSet.range (actualZeroEmbedding ρ) where
  toEquiv:={
    toFun:=fun g=>⟨actualZeroEmbedding ρ g,⟨g,rfl⟩⟩
    invFun:=fun x=>(actualGCoords ρ x.val).2
    left_inv:=fun g=>rfl
    right_inv:=by rintro ⟨x,⟨g,rfl⟩⟩;rfl}
  continuous_toFun:=continuous_of_discreteTopology
  continuous_invFun:=(actualGHomeo ρ).continuous.snd.comp continuous_subtype_val

theorem actualZeroEmbedding_discrete :DiscreteTopology (Set.range (actualZeroEmbedding ρ)):=
  (actualZeroEmbeddingHomeo ρ).discreteTopology

theorem actual_continuous_constant_symbol (m:Γ→ℂ):
    Continuous (fun x:ActualG ρ=>m (actualGCoords ρ x).2):=
  (continuous_of_discreteTopology:Continuous m).comp (actualGHomeo ρ).continuous.snd

end
end R407
