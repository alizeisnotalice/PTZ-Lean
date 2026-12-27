import Caloric.ActualRenewalOldInputJoint

/-! The paths whose decreasing list ends at the first/latest
run are dominated by that run's entire finite output, including
instantaneous closed starts. This is the first positive term of
the actual Proposition2 domination. All later correction joint
measures were defined and verified separately. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000

variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

def renewalExperimentFiniteTail {n:ℕ}(B:ℕ)(a:ℝ≥0)
    (K:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)(m:ℕ):Set (RenewalExperiment n):=
  {v|renewalExperimentElapsed B a K C x₀ m v≠⊤}

theorem renewalExperimentFiniteTail_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(m:ℕ):
    MeasurableSet (renewalExperimentFiniteTail B a K C x₀ m):=
  (measurableSet_eq_fun (renewalExperimentElapsed_measurable hB ha K hC x₀ m) measurable_const).compl

/-- All starts, both closed and open, on the entire finite newest
run. In contrast to live-tail only, this joint retains real
instantaneous closed-start atoms, as required for the first term. -/
def renewalActualJointFiniteTail {n B:ℕ}(a:ℝ≥0)
    (K:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)(m:ℕ)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(J:RenewalIncomingParam n→X):Measure (Y×X):=
  Measure.map (fun v=>(L (renewalExperimentRecord B a K C x₀ m v),J (renewalExperimentParam v)))
    ((renewalExperimentLaw n).restrict (renewalExperimentFiniteTail B a K C x₀ m))

theorem renewalActualJointFiniteTail_weighted {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(m:ℕ)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(J:RenewalIncomingParam n→X)
    (hL:Measurable L)(hJ:Measurable J)(f:X→ℝ≥0∞)(hf:Measurable f):
    Measure.map Prod.fst ((renewalActualJointFiniteTail (B:=B) a K C x₀ m L J).withDensity (f∘Prod.snd))=
      Measure.map (L∘renewalExperimentRecord B a K C x₀ m)
        ((renewalWeightedExperiment (f∘J)).restrict (renewalExperimentFiniteTail B a K C x₀ m)):=by
  let E:=renewalExperimentFiniteTail B a K C x₀ m
  let F:=L∘renewalExperimentRecord B a K C x₀ m
  let V:=J∘renewalExperimentParam (n:=n)
  have hE:=renewalExperimentFiniteTail_measurable hB ha K hC x₀ m
  have hF:Measurable F:=hL.comp (renewalExperimentRecord_measurable hB ha K hC x₀ m)
  have hV:Measurable V:=hJ.comp (renewalExperimentParam_measurable n)
  calc
    _=Measure.map F (((renewalExperimentLaw n).restrict E).withDensity (f∘V)):=
      actual_joint_transport_weighted_marginal _ F V hF hV f hf
    _=_:=by
      rw [←restrict_withDensity hE]
      rfl

/-- Exact pathwise first-run terminal domination, for an arbitrary
measurable output record. No independence or tail estimate. -/
theorem renewalLastTerminal_le_firstRun {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(J:RenewalIncomingParam n→X)
    (hL:Measurable L)(hJ:Measurable J)(f:X→ℝ≥0∞)(hf:Measurable f):
    Measure.map L (renewalActualFinalSubmeasure (B:=B) a K C x₀ (Fin.last n) (f∘J))≤
      Measure.map Prod.fst ((renewalActualJointFiniteTail (B:=B) a K C x₀ n L J).withDensity (f∘Prod.snd)):=by
  let A:=renewalFinalListFinite (B:=B) a K C x₀ (Fin.last n)
  let E:=renewalExperimentFiniteTail B a K C x₀ n
  let μ:=renewalWeightedExperiment (f∘J)
  let F:=L∘renewalExperimentRecord B a K C x₀ n
  have hA:=renewalFinalListFinite_measurable hB ha K hC x₀ (Fin.last n)
  have hF:Measurable F:=hL.comp (renewalExperimentRecord_measurable hB ha K hC x₀ n)
  have hL₀:=renewalExperimentRecord_measurable hB ha K hC x₀ 0
  have hEq:L∘renewalExperimentRecord B a K C x₀ 0=ᵐ[μ.restrict A]F:=
    (ae_restrict_mem hA).mono (fun v hv=>congrArg L
      (renewalFinalList_record_eq hB ha K hC x₀ (Fin.last n) v hv.1 hv.2))
  rw [renewalActualJointFiniteTail_weighted hB ha K hC x₀ n L J hL hJ f hf]
  unfold renewalActualFinalSubmeasure
  rw [Measure.map_map hL hL₀,Measure.map_congr hEq]
  have hSub:A⊆E:=fun _ hv=>hv.2
  change Measure.map F (μ.restrict A)≤Measure.map F (μ.restrict E)
  exact Measure.map_mono (Measure.restrict_mono hSub le_rfl) hF

variable {I:Type*}[MeasurableSpace I][Countable I][MeasurableSingletonClass I]

def renewalAggregateJointFirstRun {n B:ℕ}(a:ℝ≥0)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:I→ℝ)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y):Measure (Y×(RenewalIncomingParam n×I)):=
  Measure.sum (fun j=>renewalActualJointFiniteTail (B:=B) a (K j) C (x₀ j) n L (fun v=>(v,j)))

/-- Sum over all true prior child groups before estimating.
The output may have any target child label, including a foreign
one; there is no cardinality factor in this domination. -/
theorem renewalAggregateLastTerminal_le_firstRun {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)[∀j,IsMarkovKernel (K j)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:I→ℝ)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(hL:Measurable L)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(hf:Measurable f):
    Measure.sum (fun j=>Measure.map L (renewalActualFinalSubmeasure (B:=B) a (K j) C (x₀ j)
      (Fin.last n) (fun v=>f (v,j))))≤
      Measure.map Prod.fst ((renewalAggregateJointFirstRun (B:=B) a K C x₀ L).withDensity (f∘Prod.snd)):=by
  unfold renewalAggregateJointFirstRun
  rw [withDensity_sum,Measure.map_sum measurable_fst.aemeasurable]
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.sum_apply _ hS,Measure.sum_apply _ hS]
  apply tsum_le_tsum
  intro j
  exact Measure.le_iff'.mp (renewalLastTerminal_le_firstRun hB ha (K j) hC (x₀ j)
    L (fun v=>(v,j)) hL (measurable_id.prodMk measurable_const) f hf) S

end Caloric.Actual
