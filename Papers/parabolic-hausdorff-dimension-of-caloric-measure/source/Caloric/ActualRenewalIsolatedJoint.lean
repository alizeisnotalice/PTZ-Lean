import Caloric.ActualRenewalFirstRunOpenGate

/-! Actual full and open isolated comparison joints independent of
the signed TV construction. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

def renewalComparisonIsolatedJoint {n k:ℕ}(d:ℝ≥0)(ρ:ℝ)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase):
    Measure (RenewalComparisonJointType n k):=
  actualRecordedKernelJoint (renewalComparisonSampleLaw n k)
    (renewalComparisonIsolatedKernel d (ρ:=ρ) K hC x₀ w₀)
    (renewalComparisonOutRecord d) renewalComparisonInRecord

def renewalComparisonIsolatedOpenJoint {n k:ℕ}(d:ℝ≥0)(ρ:ℝ)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase):
    Measure (RenewalComparisonJointType n k):=
  actualRecordedKernelJoint ((renewalComparisonSampleLaw n k).restrict (renewalComparisonOpen d))
    (renewalComparisonIsolatedKernel d (ρ:=ρ) K hC x₀ w₀)
    (renewalComparisonOutRecord d) renewalComparisonInRecord

end Caloric.Actual
