import Caloric.ActualRenewalFirstRunComparison

/-! The two actual normalized first-run comparison operators on the
same original old data+uniform+new phase sample, retaining full
real output clocks and time in original units, and exactly the old
original input time/group. Both actual kernels finite. Newest
phase independent by product construction, not by replacing
an older constrained arrival law. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

abbrev RenewalComparisonSample (n k:ℕ):=RenewalComparisonOldSample n k×RenewalPhase

def renewalComparisonSampleLaw (n k:ℕ):Measure (RenewalComparisonSample n k):=
  (renewalComparisonOldSampleLaw n k).prod renewalClockMeasure

instance (n k:ℕ):SigmaFinite (renewalComparisonSampleLaw n k):=by
  unfold renewalComparisonSampleLaw renewalComparisonOldSampleLaw renewalOldParameterLaw
  infer_instance

def renewalComparisonParam {n k:ℕ}(v:RenewalComparisonSample n k):
    RenewalIncomingParam n×(Fin (k+1)→Bool):=
  renewalRestoreInput (v.1.1,v.2)

theorem renewalComparisonParam_measurable {n k:ℕ}:Measurable (renewalComparisonParam (n:=n) (k:=k)):=
  renewalRestoreInput_measurable.comp (measurable_fst.fst.prodMk measurable_snd)

def renewalComparisonSampleState {n k:ℕ}(d:ℝ≥0)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (v:RenewalComparisonSample n k):ActualNormalizedSiblingInput k:=
  (renewalComparisonState d K C x₀ w₀ v.1,v.2)

theorem renewalComparisonSampleState_measurable {n k:ℕ}(d:ℝ≥0)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase):
    Measurable (renewalComparisonSampleState d K C x₀ w₀):=
  ((renewalComparisonState_measurable d K hC x₀ w₀).comp measurable_fst).prodMk measurable_snd

def renewalComparisonOutRecord {n k:ℕ}(d:ℝ≥0)
    (v:RenewalComparisonSample n k×(ℝ×(Fin (k+1)→Bool))):
    RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool)):=
  ((renewalComparisonParam v.1).1.1,(d:ℝ)*v.2.1,v.2.2)

theorem renewalComparisonOutRecord_measurable {n k:ℕ}(d:ℝ≥0):
    Measurable (renewalComparisonOutRecord (n:=n) (k:=k) d):=
  ((renewalComparisonParam_measurable.comp measurable_fst).fst.fst).prodMk
    ((measurable_const.mul measurable_snd.fst).prodMk measurable_snd.snd)

def renewalComparisonInRecord {n k:ℕ}(v:RenewalComparisonSample n k):
    RenewalOldInput n×(Fin (k+1)→Bool):=v.1.1

theorem renewalComparisonInRecord_measurable {n k:ℕ}:Measurable (renewalComparisonInRecord (n:=n) (k:=k)):=
  measurable_fst.fst

def renewalComparisonCompactKernel {n k:ℕ}(d:ℝ≥0){ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase):
    Kernel (RenewalComparisonSample n k) (ℝ×(Fin (k+1)→Bool)):=
  (actualNormalizedCompactOutput hρ hρ1).comap
    (renewalComparisonSampleState d K C x₀ w₀) (renewalComparisonSampleState_measurable d K hC x₀ w₀)

def renewalComparisonIsolatedKernel {n k:ℕ}(d:ℝ≥0){ρ:ℝ}
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase):
    Kernel (RenewalComparisonSample n k) (ℝ×(Fin (k+1)→Bool)):=
  (actualNormalizedIsolatedOutput ρ).comap
    (renewalComparisonSampleState d K C x₀ w₀) (renewalComparisonSampleState_measurable d K hC x₀ w₀)

instance {n k:ℕ}(d:ℝ≥0){ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase):
    IsFiniteKernel (renewalComparisonCompactKernel d hρ hρ1 K hC x₀ w₀):=by unfold renewalComparisonCompactKernel;infer_instance

instance {n k:ℕ}(d:ℝ≥0){ρ:ℝ}
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase):
    IsFiniteKernel (renewalComparisonIsolatedKernel d (ρ:=ρ) K hC x₀ w₀):=by unfold renewalComparisonIsolatedKernel;infer_instance

/-- Actual open gate at the genuine physical incoming time
divided by the true newest scale. It depends only on the old
time and the independent newborn phase, not on the uniform. -/
def renewalComparisonOpen {n k:ℕ}(d:ℝ≥0):Set (RenewalComparisonSample n k):=
  {v|renewalActualOpenAt (v.1.1.1.2/(d:ℝ)) v.2}

theorem renewalComparisonOpen_measurable {n k:ℕ}(d:ℝ≥0):
    MeasurableSet (renewalComparisonOpen (n:=n) (k:=k) d):=
  ((measurable_fst.fst.fst.snd.div_const _).prodMk measurable_snd) renewalActualOpenAt_joint_measurable

theorem renewalComparisonKernels_closed {n k:ℕ}(d:ℝ≥0){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (v:RenewalComparisonSample n k)(hv:v∉renewalComparisonOpen d):
    renewalComparisonCompactKernel d hρ (by linarith) K hC x₀ w₀ v=
      renewalComparisonIsolatedKernel d (ρ:=ρ) K hC x₀ w₀ v:=
  actualNormalizedSiblingComparison_closed hρ hρ3 (renewalComparisonSampleState d K C x₀ w₀ v) hv

end Caloric.Actual
