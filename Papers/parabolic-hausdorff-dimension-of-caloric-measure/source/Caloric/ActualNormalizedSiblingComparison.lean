import Caloric.ActualNormalizedSiblingGeometry
import Caloric.ActualRenewalLabelComparison

/-! The actual isolated pair comparison and actual full compact
comparison, in physical newest-window normalized units. Same
incoming time and label, true representative in its child, exact
a.e.-invisible group clamp for arbitrary sampled compact location.
On closed starts the true time/label measures coincide pointwise,
so the positive comparison can charge only actual open starts.
Source-only; actual L8 TV bound is separate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

abbrev ActualNormalizedSiblingInput (k:ℕ):=((Fin (k+1)→Bool)×RenewalReleaseState)×RenewalPhase

def actualNormalizedCompactStart {k:ℕ}(ρ:ℝ)(e:Fin (k+1)→Bool)(s:RenewalReleaseState):RenewalReleaseState:=
  (s.1,actualNormalizedGroupClamp ρ e s.2)

def actualNormalizedIsolatedStart {k:ℕ}(ρ:ℝ)(e:Fin (k+1)→Bool)(s:RenewalReleaseState):RenewalReleaseState:=
  (s.1,actualNormalizedCantorRep ρ e)

theorem actualNormalizedCompactStart_measurable {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    (e:Fin (k+1)→Bool):Measurable (actualNormalizedCompactStart ρ e):=
  measurable_fst.prodMk ((actualNormalizedGroupClamp_measurable hρ hρ1 e).comp measurable_snd)

theorem actualNormalizedIsolatedStart_measurable {k:ℕ}(ρ:ℝ)(e:Fin (k+1)→Bool):
    Measurable (actualNormalizedIsolatedStart ρ e):=measurable_fst.prodMk measurable_const

def actualNormalizedCompactOutput {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1):
    Kernel (ActualNormalizedSiblingInput k) (ℝ×(Fin (k+1)→Bool)):=
  renewalLabelAcceptedOutputKernel (fun _:Fin (k+1)→Bool=>actualRescaledCantor ρ (k+1))
    (fun _=>(actualRescaledCantor_compact hρ hρ1).isClosed)
    (actualNormalizedCompactStart ρ) (actualNormalizedCompactStart_measurable hρ hρ1) (actualSpatialLabel ρ)

def actualNormalizedIsolatedOutput {k:ℕ}(ρ:ℝ):
    Kernel (ActualNormalizedSiblingInput k) (ℝ×(Fin (k+1)→Bool)):=
  renewalLabelAcceptedOutputKernel (actualNormalizedSibling ρ)
    (fun e=>(actualNormalizedSibling_compact ρ e).isClosed)
    (actualNormalizedIsolatedStart ρ) (actualNormalizedIsolatedStart_measurable ρ) (actualSpatialLabel ρ)

instance {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1):IsFiniteKernel (actualNormalizedCompactOutput (k:=k) hρ hρ1):=by
  unfold actualNormalizedCompactOutput
  infer_instance

instance {k:ℕ}(ρ:ℝ):IsFiniteKernel (actualNormalizedIsolatedOutput (k:=k) ρ):=by
  unfold actualNormalizedIsolatedOutput
  infer_instance

theorem actualNormalizedSiblingComparison_closed {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (v:ActualNormalizedSiblingInput k)(hClosed:¬renewalActualOpenAt v.1.2.1 v.2):
    actualNormalizedCompactOutput hρ (by linarith) v=actualNormalizedIsolatedOutput ρ v:=by
  have hρ1:ρ<1:=by linarith
  let e:=v.1.1
  let x:=v.1.2.2
  have hX:actualNormalizedGroupClamp ρ e x∈actualSpatialGroup ρ e:=
    actualNormalizedGroupClamp_mem hρ hρ1 e x
  have hC:actualNormalizedGroupClamp ρ e x∈actualRescaledCantor ρ (k+1):=
    mem_iUnion.mpr ⟨e,hX⟩
  have hD:actualNormalizedCantorRep ρ e∈actualNormalizedSibling ρ e:=
    actualNormalizedSibling_rep_mem ρ e
  have hl:=actualSpatialLabel_measurable (k:=k+1) hρ hρ3
  have hLabel:=actualSpatialLabel_eq hρ hρ3 hX
  have hLabel':=actualNormalizedCantorRep_label hρ hρ3 e
  unfold actualNormalizedCompactOutput actualNormalizedIsolatedOutput
  exact renewalLabelAcceptedComparison_closed
    (fun _:Fin (k+1)→Bool=>actualRescaledCantor ρ (k+1))
    (actualNormalizedSibling ρ)
    (fun _=>(actualRescaledCantor_compact hρ hρ1).isClosed)
    (fun e=>(actualNormalizedSibling_compact ρ e).isClosed)
    (actualNormalizedCompactStart ρ) (actualNormalizedIsolatedStart ρ)
    (actualNormalizedCompactStart_measurable hρ hρ1) (actualNormalizedIsolatedStart_measurable ρ)
    (actualSpatialLabel ρ) hl v hC hD rfl rfl hLabel hLabel' hClosed

end Caloric.Actual
