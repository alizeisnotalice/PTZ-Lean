import Caloric.ActualPhysicalSiblingCantor
import Caloric.ActualRenewalAnalyticReport

/-! Exact original rightmost representatives, not arbitrary
points of the right length. The zero-completed word belongs to
its literal Cantor piece. Replacing an exceptional sampled
location outside its own group by its representative preserves
a.e. supported input laws and makes the true closed-start gate
pointwise for every input sample. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 750000

def actualZeroComplete {k:ℕ}(e:Fin k→Bool)(j:ℕ):Bool:=
  if h:j<k then e ⟨j,h⟩ else false

theorem actualZeroComplete_prefix {k:ℕ}(e:Fin k→Bool)(i:Fin k):
    actualZeroComplete e i.val=e i:=by
  simp [actualZeroComplete,i.isLt]

theorem actualZeroComplete_tail {k:ℕ}(e:Fin k→Bool)(j:ℕ):
    actualZeroComplete e (j+k)=false:=by
  simp [actualZeroComplete,show ¬j+k<k by omega]

theorem actualCantorPrefix_mem {k:ℕ}{ρ:ℝ}(hρ:0≤ρ)(hρ1:ρ<1)
    (b:ℝ)(e:Fin k→Bool):
    cantorPrefix b ρ e∈cantorPiece b ρ e:=by
  let u:=actualZeroComplete e
  have hu:∀i:Fin k,u i=e i:=actualZeroComplete_prefix e
  have hTail:∀j:ℕ,digit (u (j+k))*ρ^(j+k)=0:=by
    intro j
    change digit (actualZeroComplete e (j+k))*ρ^(j+k)=0
    rw [actualZeroComplete_tail e j]
    simp [digit]
  refine ⟨u,hu,?_⟩
  rw [cantorValue_prefix_tail hρ hρ1 b u k,show (fun i:Fin k=>u i.val)=e from funext hu,
    show (fun j:ℕ=>digit (u (j+k))*ρ^(j+k))=(fun _:ℕ=>(0:ℝ)) from funext hTail]
  simp

def actualNormalizedCantorRep {k:ℕ}(ρ:ℝ)(e:Fin k→Bool):Spatial 1:=
  renewalScalarPoint (rescaledCantorPoint ((1/2:ℝ)^18) ρ e)

theorem actualNormalizedCantorRep_group {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    (e:Fin k→Bool):actualNormalizedCantorRep ρ e∈actualSpatialGroup ρ e:=by
  rw [actualSpatialGroup_coordinate e]
  change rescaledCantorPoint ((1/2:ℝ)^18) ρ e∈rescaledCantorPiece ((1/2:ℝ)^18) ρ e
  unfold rescaledCantorPoint rescaledCantorPiece
  exact ⟨cantorPrefix _ ρ e,actualCantorPrefix_mem hρ.le hρ1 _ e,rfl⟩

theorem actualNormalizedCantorRep_label {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)(e:Fin k→Bool):
    actualSpatialLabel ρ (actualNormalizedCantorRep ρ e)=e:=
  actualSpatialLabel_eq hρ hρ3 (actualNormalizedCantorRep_group hρ (by linarith) e)

def actualNormalizedSibling {k:ℕ}(ρ:ℝ)(e:Fin (k+1)→Bool):Set (Spatial 1):=
  {actualNormalizedCantorRep ρ (actualCantorChild (actualBinaryWordSplit k e).1 false),
    actualNormalizedCantorRep ρ (actualCantorChild (actualBinaryWordSplit k e).1 true)}

theorem actualNormalizedSibling_compact {k:ℕ}(ρ:ℝ)(e:Fin (k+1)→Bool):
    IsCompact (actualNormalizedSibling ρ e):=
  isCompact_singleton.insert _

theorem actualNormalizedSibling_rep_mem {k:ℕ}(ρ:ℝ)(e:Fin (k+1)→Bool):
    actualNormalizedCantorRep ρ e∈actualNormalizedSibling ρ e:=by
  have he:actualCantorChild (actualBinaryWordSplit k e).1 (actualBinaryWordSplit k e).2=e:=
    (actualBinaryWordSplit k).symm_apply_apply e
  change actualNormalizedCantorRep ρ e=actualNormalizedCantorRep ρ (actualCantorChild (actualBinaryWordSplit k e).1 false)∨
    actualNormalizedCantorRep ρ e=actualNormalizedCantorRep ρ (actualCantorChild (actualBinaryWordSplit k e).1 true)
  have h:(actualBinaryWordSplit k e).2=false∨(actualBinaryWordSplit k e).2=true:=by
    cases (actualBinaryWordSplit k e).2 <;> simp
  rcases h with h|h
  · left
    rw [←h]
    exact congrArg (actualNormalizedCantorRep ρ) he.symm
  · right
    rw [←h]
    exact congrArg (actualNormalizedCantorRep ρ) he.symm

def actualNormalizedGroupClamp {k:ℕ}(ρ:ℝ)(e:Fin k→Bool)(x:Spatial 1):Spatial 1:=
  if x∈actualSpatialGroup ρ e then x else actualNormalizedCantorRep ρ e

theorem actualNormalizedGroupClamp_measurable {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(e:Fin k→Bool):
    Measurable (actualNormalizedGroupClamp ρ e):=
  Measurable.ite (actualSpatialGroup_compact hρ hρ1 e).isClosed.measurableSet measurable_id measurable_const

theorem actualNormalizedGroupClamp_mem {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(e:Fin k→Bool)(x:Spatial 1):
    actualNormalizedGroupClamp ρ e x∈actualSpatialGroup ρ e:=by
  by_cases h:x∈actualSpatialGroup ρ e
  · simp [actualNormalizedGroupClamp,h]
  · simpa [actualNormalizedGroupClamp,h] using actualNormalizedCantorRep_group hρ hρ1 e

theorem actualNormalizedGroupClamp_measure {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(e:Fin k→Bool)
    (μ:Measure (Spatial 1))(hμ:∀ᵐx∂μ,x∈actualSpatialGroup ρ e):
    Measure.map (actualNormalizedGroupClamp ρ e) μ=μ:=by
  have hId:actualNormalizedGroupClamp ρ e=ᵐ[μ]id:=hμ.mono (fun x hx=>by simp [actualNormalizedGroupClamp,hx])
  rw [Measure.map_congr hId,Measure.map_id]

end Caloric.Actual
