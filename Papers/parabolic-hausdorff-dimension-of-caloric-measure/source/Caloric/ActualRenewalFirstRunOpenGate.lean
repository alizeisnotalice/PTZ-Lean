import Caloric.ActualRenewalFirstRunJointIdentity
import Caloric.ActualRecordedKernelInputGate

/-! Exact restriction of full actual newest-run joint to the
open-input gate. The original full output clock record plus the
retained old input time determine this gate, despite removal of
the newest input phase. Thus the open-only transport appearing
in Lemma7 really is the same positive part of the comparison
joint, not another distribution. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1100000

abbrev RenewalComparisonJointType (n k:ℕ):=
  (RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool)))×(RenewalOldInput n×(Fin (k+1)→Bool))

def renewalComparisonOutputGate {n k:ℕ}(d:ℝ≥0):Set (RenewalComparisonJointType n k):=
  {z|renewalActualOpenAt (z.2.1.2/(d:ℝ)) (z.1.1 (Fin.last n))}

theorem renewalComparisonOutputGate_measurable {n k:ℕ}(d:ℝ≥0):
    MeasurableSet (renewalComparisonOutputGate (n:=n) (k:=k) d):=by
  have hZ:Measurable (fun z:RenewalComparisonJointType n k=>(z.2.1.2/(d:ℝ),z.1.1 (Fin.last n))):=
    (measurable_snd.fst.snd.div_const _).prodMk ((measurable_pi_apply (Fin.last n)).comp measurable_fst.fst)
  exact hZ renewalActualOpenAt_joint_measurable

theorem renewalComparisonOutputGate_eq {n k:ℕ}(d:ℝ≥0)
    (v:RenewalComparisonSample n k)(y:ℝ×(Fin (k+1)→Bool)):
    (renewalComparisonOutRecord d (v,y),renewalComparisonInRecord v)∈renewalComparisonOutputGate d↔
      v∈renewalComparisonOpen d:=by
  change renewalActualOpenAt (v.1.1.1.2/(d:ℝ))
    ((renewalComparisonParam v).1.1 (Fin.last n))↔renewalActualOpenAt (v.1.1.1.2/(d:ℝ)) v.2
  rw [show (renewalComparisonParam v).1.1 (Fin.last n)=v.2 from renewalRestoreInput_newest _ _]

theorem renewalActualFirstRun_projected_restrict_open {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3):
    let d:=renewalYoungestLength B a n
    let L:=renewalAnalyticPhysicalReport (n:=n) (k:=k+1) ρ d
    (actualJointInputMap (renewalAggregateJointFirstRun (B:=B) a K C x₀ L) renewalOldInputRecord).restrict
        (renewalComparisonOutputGate d)=
      actualJointInputMap (renewalAggregateJointLiveTail (B:=B) a K C x₀ n L) renewalOldInputRecord:=by
  intro d L
  let I:=Fin (k+1)→Bool
  let O:=RenewalFamily (n+1)×(ℝ×I)
  let A:O×(RenewalIncomingParam n×I)→RenewalComparisonJointType n k:=
    fun v=>(v.1,renewalOldInputRecord v.2)
  have hA:Measurable A:=measurable_fst.prodMk (renewalOldInputRecord_measurable.comp measurable_snd)
  have hL:Measurable L:=renewalAnalyticPhysicalReport_measurable hρ hρ3 d
  have hGate:=renewalComparisonOutputGate_measurable (n:=n) (k:=k) d
  have hd: (d:ℝ)=renewalListScale B a n:=renewalYoungestLength_coe hB ha n
  unfold actualJointInputMap renewalAggregateJointFirstRun renewalAggregateJointLiveTail
  change (Measure.map A (Measure.sum _)).restrict (renewalComparisonOutputGate d)=Measure.map A (Measure.sum _)
  rw [Measure.map_sum hA.aemeasurable,Measure.map_sum hA.aemeasurable,Measure.restrict_sum _ hGate]
  congr 1
  funext i
  let P:RenewalExperiment n→O×(RenewalIncomingParam n×I):=
    fun v=>(L (renewalExperimentRecord B a (K i) C (x₀ i) n v),(renewalExperimentParam v,i))
  have hP:Measurable P:=(hL.comp (renewalExperimentRecord_measurable hB ha (K i) hC (x₀ i) n)).prodMk
    ((renewalExperimentParam_measurable n).prodMk measurable_const)
  let E:=renewalExperimentFiniteTail B a (K i) C (x₀ i) n
  let F:=renewalExperimentLiveTail B a (K i) C (x₀ i) n
  have hE:=renewalExperimentFiniteTail_measurable hB ha (K i) hC (x₀ i) n
  have hF:=renewalExperimentLiveTail_measurable hB ha (K i) hC (x₀ i) n
  change (Measure.map A (Measure.map P ((renewalExperimentLaw n).restrict E))).restrict _=
    Measure.map A (Measure.map P ((renewalExperimentLaw n).restrict F))
  rw [Measure.map_map hA hP,Measure.map_map hA hP,Measure.restrict_map (hA.comp hP) hGate,
    Measure.restrict_restrict ((hA.comp hP) hGate)]
  have he:((A∘P) ⁻¹' renewalComparisonOutputGate d)∩E=F:=by
    ext v
    change (renewalActualOpenAt (v.2.1/(d:ℝ)) (v.1 (Fin.last n))∧
      renewalExperimentElapsed B a (K i) C (x₀ i) n v≠⊤)↔
    (renewalActualOpenAt (v.2.1/renewalListScale B a n) (v.1 (Fin.last n))∧
      renewalExperimentElapsed B a (K i) C (x₀ i) n v≠⊤)
    rw [hd]
  rw [he]

/-- Hence the actual open-gated compact comparison joint is
exactly the projected positive live-tail transport. -/
theorem renewalComparisonCompactJoint_open_eq {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hInd:∀i,renewalNewestIndependent (fun v=>K i v))
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (hNorm:renewalNormalizedCarrier (renewalYoungestLength B a n) C=actualRescaledCantor ρ (k+1))
    (x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (G:(Fin (k+1)→Bool)→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hGC:∀i,G i⊆renewalScalarCarrier C)(hKS:∀i v,∀ᵐx∂K i v,x∈G i)
    (hGroup:∀i x,x∈G i→(√(renewalYoungestLength B a n:ℝ))⁻¹•renewalScalarPoint x∈actualSpatialGroup ρ i):
    let d:=renewalYoungestLength B a n
    let L:=renewalAnalyticPhysicalReport (n:=n) (k:=k+1) ρ d
    actualJointInputMap (renewalAggregateJointLiveTail (B:=B) a K C x₀ n L) renewalOldInputRecord=
      actualRecordedKernelJoint ((renewalComparisonSampleLaw n k).restrict (renewalComparisonOpen d))
        (renewalComparisonCompactKernel d hρ (by linarith) K hC x₀ w₀)
        (renewalComparisonOutRecord d) renewalComparisonInRecord:=by
  intro d L
  rw [←renewalActualFirstRun_projected_restrict_open hB ha K hC x₀ hρ hρ3,
    renewalComparisonCompactJoint_eq hB ha hρ hρ3 K hInd hC hNorm x₀ w₀ G hG hGC hKS hGroup]
  exact actualRecordedKernelJoint_input_restrict _ _ _ _ (renewalComparisonOutRecord_measurable d)
    renewalComparisonInRecord_measurable (renewalComparisonOpen_measurable d)
    (renewalComparisonOutputGate_measurable d) (renewalComparisonOutputGate_eq d)

end Caloric.Actual
