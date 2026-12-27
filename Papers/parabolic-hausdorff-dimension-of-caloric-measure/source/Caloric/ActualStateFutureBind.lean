import Caloric.ActualKernelJensen
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Exact state/future product propagation for successive physical
stops. Per-state full independent future identities suffice; by
Tonelli the factorization holds after arbitrary state distributions.
Subkernel selection is included by a genuine measurable event. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Function

variable {S T W:Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace W]

theorem actual_state_future_bind (μ:Measure S) (P:Measure W) [SFinite P]
    (K:S→Measure T) (hK:Measurable K)
    (F:S×W→T×W) (hF:Measurable F) {E:Set (S×W)} (hE:MeasurableSet E)
    (hState:∀ s,Measure.map (fun w=>F (s,w)) (P.restrict (Prod.mk s ⁻¹' E))=(K s).prod P) :
    Measure.map F ((μ.prod P).restrict E)=(μ.bind K).prod P := by
  ext U hU
  rw [Measure.map_apply hF hU,Measure.restrict_apply (hF hU),
    Measure.prod_apply ((hF hU).inter hE),Measure.prod_apply hU]
  have hG : Measurable (fun t=>P (Prod.mk t ⁻¹' U)) := measurable_measure_prodMk_left hU
  rw [Measure.lintegral_bind hK.aemeasurable hG.aemeasurable]
  apply lintegral_congr
  intro s
  have hFs : Measurable (fun w=>F (s,w)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have he := congrArg (fun m:Measure (T×W)=>m U) (hState s)
  rw [Measure.map_apply hFs hU,Measure.restrict_apply (hFs hU),Measure.prod_apply hU] at he
  exact he

/-- A pointwise next-state marginal proof plus genuine per-state full
future independence can be iterated without assuming new independence
on a random history. -/
theorem actual_state_future_bind_unrestricted (μ:Measure S) (P:Measure W) [SFinite P]
    (K:S→Measure T) (hK:Measurable K)
    (F:S×W→T×W) (hF:Measurable F)
    (hState:∀ s,Measure.map (fun w=>F (s,w)) P=(K s).prod P) :
    Measure.map F (μ.prod P)=(μ.bind K).prod P := by
  have h := actual_state_future_bind μ P K hK F hF (E:=univ) MeasurableSet.univ
    (fun s=>by simpa using hState s)
  simpa using h

end Caloric.Actual
