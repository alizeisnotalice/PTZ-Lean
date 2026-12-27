import Caloric.ActualRenewalFirstTerminalDomination

/-! Exact all-terminal-list measure upper bound. The true paths
whose final list is the single newest run are bounded by its
complete (closed AND open) physical law; all earlier terminal
indices are the actual supported positive correction joints.
This is the actual summation interface of Proposition2, not a
model decomposition. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000

variable {I Y:Type*}[MeasurableSpace I][Countable I][MeasurableSingletonClass I][MeasurableSpace Y]

theorem renewalAggregateTerminal_le_first_and_corrections {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)[∀j,IsMarkovKernel (K j)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:I→ℝ)(hx₀:∀j,renewalScalarPoint (x₀ j)∈C)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(hL:Measurable L)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(hf:Measurable f)
    (hOlder:∀(j:I)(w:RenewalFamily (n+1))(t:ℝ)(l:Fin (n+1)),
      l.val<n → renewalActualOpenAt (t/renewalListScale B a l.val) (w l)→f ((w,t),j)=0):
    Measure.sum (fun j:I=>Measure.sum (fun i:Fin (n+1)=>Measure.map L
      (renewalActualFinalSubmeasure (B:=B) a (K j) C (x₀ j) i (fun v=>f (v,j)))))≤
    Measure.map Prod.fst ((renewalAggregateJointFirstRun (B:=B) a K C x₀ L).withDensity (f∘Prod.snd))+
      Measure.sum (fun i:Fin n=>Measure.map Prod.fst
        ((renewalAggregateJointCorrection (B:=B) a K C x₀ i.castSucc L).withDensity (f∘Prod.snd))):=by
  let T(j:I)(i:Fin (n+1)):Measure Y:=
    Measure.map L (renewalActualFinalSubmeasure (B:=B) a (K j) C (x₀ j) i (fun v=>f (v,j)))
  let Q(i:Fin (n+1)):Measure Y:=Measure.sum (fun j=>T j i)
  let P:=Measure.map Prod.fst ((renewalAggregateJointFirstRun (B:=B) a K C x₀ L).withDensity (f∘Prod.snd))
  let R(i:Fin n):Measure Y:=Measure.map Prod.fst
    ((renewalAggregateJointCorrection (B:=B) a K C x₀ i.castSucc L).withDensity (f∘Prod.snd))
  have hQ(i:Fin n):Q i.castSucc=R i:=
    (renewalAggregateJointCorrection_weighted hB ha K hC x₀ hx₀ i.castSucc
      (Fin.castSucc_lt_last i) L hL f hf hOlder).symm
  have hLast:Q (Fin.last n)≤P:=renewalAggregateLastTerminal_le_firstRun hB ha K hC x₀ L hL f hf
  change Measure.sum (fun j=>Measure.sum (T j))≤P+Measure.sum R
  calc
    _=Measure.sum Q:=Measure.sum_comm T
    _=(∑i:Fin n,Q i.castSucc)+Q (Fin.last n):=by rw [Measure.sum_fintype,Fin.sum_univ_castSucc]
    _≤(∑i:Fin n,R i)+P:=add_le_add (Finset.sum_le_sum (fun i _=>(hQ i).le)) hLast
    _=_:=by rw [Measure.sum_fintype,add_comm]

end Caloric.Actual
