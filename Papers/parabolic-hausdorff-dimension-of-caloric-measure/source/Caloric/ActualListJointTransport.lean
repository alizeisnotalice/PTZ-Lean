import Caloric.ActualNormalizedColumnGlobal
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! True joint chronological input/output measure, with independent
newest renewal phase and real location Markov kernel depending only
on old environments, input time and label. Actual first-contact
record, finite-event restriction, actual countable label space. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

abbrev ClockOld (n:ℕ):=Fin n→ RenewalPhase
abbrev ClockEnvironment (n:ℕ):=ClockOld n×RenewalPhase
abbrev CantorLabel (k:ℕ):=Fin k→ Bool
abbrev ListInput (n k:ℕ):=ClockOld n×(ℝ×CantorLabel k)
abbrev ListOutput (n k:ℕ):=ClockEnvironment n×(ℝ×CantorLabel k)
abbrev ListInputSample (n k:ℕ):=((ListInput n k×RenewalPhase)×Spatial 1)×SpatialPath 1

def listPhaseAssembly {n:ℕ}(w:ClockEnvironment n):ClockListPhase (n+1):=
  Fin.lastCases w.2 w.1

lemma listPhaseAssembly_continuous (n:ℕ):Continuous (listPhaseAssembly (n:=n)) := by
  apply continuous_pi
  intro k
  induction k using Fin.lastCases with
  | last =>
    have he:(fun w:ClockEnvironment n=>listPhaseAssembly w (Fin.last n))=Prod.snd:=by
      funext w
      simp [listPhaseAssembly]
    rw [he]
    exact continuous_snd
  | cast i =>
    have he:(fun w:ClockEnvironment n=>listPhaseAssembly w i.castSucc)=(fun old:ClockOld n=>old i)∘Prod.fst:=by
      funext w
      simp [listPhaseAssembly]
    rw [he]
    exact (continuous_apply i).comp continuous_fst

lemma listPhaseAssembly_newest {n:ℕ}(w:ClockEnvironment n):
    listPhaseAssembly w (listNewest (N:=n+1) (by omega))=w.2 := by
  have he:listNewest (N:=n+1) (by omega)=Fin.last n:=Fin.ext (by simp [listNewest])
  rw [he];simp [listPhaseAssembly]

def oldClockMeasure (n:ℕ):Measure (ClockOld n):=Measure.pi (fun _=>renewalClockMeasure)
instance oldClockMeasure_probability (n:ℕ):IsProbabilityMeasure (oldClockMeasure n):=by
  unfold oldClockMeasure;infer_instance

def listInputReference (n k:ℕ):Measure (ListInput n k):=
  (oldClockMeasure n).prod (volume.prod Measure.count)

def listOutputReference (n k:ℕ):Measure (ListOutput n k):=
  ((oldClockMeasure n).prod renewalClockMeasure).prod (volume.prod Measure.count)

instance listInputReference_sigmaFinite (n k:ℕ):SigmaFinite (listInputReference n k):=by
  unfold listInputReference;infer_instance
instance listOutputReference_sigmaFinite (n k:ℕ):SigmaFinite (listOutputReference n k):=by
  unfold listOutputReference;infer_instance

def liftedLocationKernel {n k:ℕ}(κ:Kernel (ListInput n k) (Spatial 1)):
    Kernel (ListInput n k×RenewalPhase) (Spatial 1):=κ.comap Prod.fst measurable_fst

instance liftedLocationKernel_markov {n k:ℕ}(κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]:
    IsMarkovKernel (liftedLocationKernel κ):=by unfold liftedLocationKernel;infer_instance

def listSampleMeasure {n k:ℕ}(κ:Kernel (ListInput n k) (Spatial 1)):Measure (ListInputSample n k):=
  (((listInputReference n k)⊗ₘKernel.const _ renewalClockMeasure)⊗ₘliftedLocationKernel κ).prod (wienerMeasure 1)

def listSampleInput {n k:ℕ}(p:ListInputSample n k):ListInput n k:=p.1.1.1
def listSampleEnvironment {n k:ℕ}(p:ListInputSample n k):ClockEnvironment n:=(p.1.1.1.1,p.1.1.2)
def listSampleTime {n k:ℕ}(p:ListInputSample n k):ℝ:=p.1.1.1.2.1
def listSampleState {n k:ℕ}(p:ListInputSample n k):SpaceTime 1:=(p.1.2,timeMake (listSampleTime p))
def listSamplePath {n k:ℕ}(p:ListInputSample n k):SpatialPath 1:=p.2

lemma listSampleInput_measurable {n k:ℕ}:Measurable (listSampleInput (n:=n) (k:=k)):=measurable_fst.fst.fst
lemma listSampleEnvironment_continuous {n k:ℕ}:Continuous (listSampleEnvironment (n:=n) (k:=k)):=
  continuous_fst.fst.fst.fst.prodMk continuous_fst.fst.snd
lemma listSampleTime_measurable {n k:ℕ}:Measurable (listSampleTime (n:=n) (k:=k)):=measurable_fst.fst.fst.snd.fst
lemma listSampleState_measurable {n k:ℕ}:Measurable (listSampleState (n:=n) (k:=k)):=
  measurable_fst.snd.prodMk (continuous_timeMake.measurable.comp listSampleTime_measurable)

def listSampleExit {n k:ℕ}(B:ℕ)(ρ:ℝ)(p:ListInputSample n k):ℝ≥0∞:=
  actualListExitTime (actualRescaledCantor ρ k) (normalizedListLength B (n+1)) (normalizedListOnset B (n+1))
    (listPhaseAssembly (listSampleEnvironment p)) (listSampleState p,listSamplePath p)

def listSampleContact {n k:ℕ}(B:ℕ)(ρ:ℝ)(p:ListInputSample n k):SpaceTime 1:=
  actualListContactPoint (actualRescaledCantor ρ k) (normalizedListLength B (n+1)) (normalizedListOnset B (n+1))
    (listPhaseAssembly (listSampleEnvironment p)) (listSampleState p,listSamplePath p)

def listSampleClockPath {n k:ℕ}(p:ListInputSample n k):ClockListPhase (n+1)×ListPathSample:=
  (listPhaseAssembly (listSampleEnvironment p),(listSampleState p,listSamplePath p))

lemma listSampleClockPath_measurable {n k:ℕ}:Measurable (listSampleClockPath (n:=n) (k:=k)) := by
  have hW:Measurable (fun p:ListInputSample n k=>listPhaseAssembly (listSampleEnvironment p)):=
    ((listPhaseAssembly_continuous n).comp listSampleEnvironment_continuous).measurable
  have hS:Measurable (listSampleState (n:=n) (k:=k)):=listSampleState_measurable
  have hP:Measurable (listSamplePath (n:=n) (k:=k)):=measurable_snd
  exact hW.prodMk (hS.prodMk hP)

lemma listSampleExit_measurable {n k:ℕ}(B:ℕ){ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1):
    Measurable (listSampleExit (n:=n) (k:=k) B ρ) := by
  let T (w:ClockListPhase (n+1)×ListPathSample):=actualListExitTime (actualRescaledCantor ρ k)
    (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) w.1 w.2
  have hT:Measurable T:=actualListExitTime_joint_measurable (actualRescaledCantor_compact hρ hρ1).isClosed
    (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) (normalizedListOnset_continuous B (n+1))
  change Measurable (T∘listSampleClockPath (n:=n) (k:=k))
  exact hT.comp listSampleClockPath_measurable

lemma listSampleContact_measurable {n k:ℕ}(B:ℕ){ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1):
    Measurable (listSampleContact (n:=n) (k:=k) B ρ) := by
  let T(w:ClockListPhase (n+1)×ListPathSample):=actualListContactPoint (actualRescaledCantor ρ k)
    (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) w.1 w.2
  have hT:Measurable T:=actualListContactPoint_joint_measurable (actualRescaledCantor_compact hρ hρ1).isClosed
    (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) (normalizedListOnset_continuous B (n+1))
  change Measurable (T∘listSampleClockPath (n:=n) (k:=k))
  exact hT.comp listSampleClockPath_measurable

def listSampleLive {n k:ℕ}(B:ℕ)(ρ:ℝ):Set (ListInputSample n k):=
  {p|renewalActualOpenAt (listSampleTime p) (listSampleEnvironment p).2∧listSampleExit B ρ p≠⊤}

lemma listSampleLive_measurable {n k:ℕ}(B:ℕ){ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1):
    MeasurableSet (listSampleLive (n:=n) (k:=k) B ρ) := by
  let W(p:ListInputSample n k):RenewalPhase×ℝ:=((listSampleEnvironment p).2,listSampleTime p)
  have hW:Measurable W:=(listSampleEnvironment_continuous (n:=n) (k:=k)).measurable.snd.prodMk listSampleTime_measurable
  have hOpen:MeasurableSet (W⁻¹'{v:RenewalPhase×ℝ|renewalActualOpenAt v.2 v.1}):=
    hW renewalActualOpenAt_joint_open.measurableSet
  have hT:Measurable (listSampleExit (n:=n) (k:=k) B ρ):=listSampleExit_measurable B hρ hρ1
  have hFinite:MeasurableSet {p:ListInputSample n k|listSampleExit B ρ p≠⊤}:=
    (measurableSet_eq_fun hT measurable_const).compl
  exact hOpen.inter hFinite

def listSampleOutput {n k:ℕ}(B:ℕ)(ρ:ℝ)(p:ListInputSample n k):ListOutput n k:=
  (listSampleEnvironment p,(listSampleTime p+(listSampleExit B ρ p).toReal,
      actualSpatialLabel ρ (listSampleContact B ρ p).1))

lemma listSampleOutput_measurable {n k:ℕ}(B:ℕ){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3):
    Measurable (listSampleOutput (n:=n) (k:=k) B ρ) := by
  have hW:Measurable (listSampleEnvironment (n:=n) (k:=k)):=listSampleEnvironment_continuous.measurable
  have hS:Measurable (listSampleTime (n:=n) (k:=k)):=listSampleTime_measurable
  have hT:Measurable (listSampleExit (n:=n) (k:=k) B ρ):=listSampleExit_measurable B hρ (by linarith)
  have hC:Measurable (listSampleContact (n:=n) (k:=k) B ρ):=listSampleContact_measurable B hρ (by linarith)
  have hL:Measurable (actualSpatialLabel (k:=k) ρ):=actualSpatialLabel_measurable hρ hρ3
  exact hW.prodMk ((hS.add (ENNReal.measurable_toReal.comp hT)).prodMk (hL.comp hC.fst))

def actualListJointTransport {n k:ℕ}(B:ℕ)(ρ:ℝ)(κ:Kernel (ListInput n k) (Spatial 1)):
    Measure (ListOutput n k×ListInput n k):=
  Measure.map (fun p=>(listSampleOutput B ρ p,listSampleInput p))
    ((listSampleMeasure κ).restrict (listSampleLive B ρ))

theorem actualListJointTransport_integral {n k:ℕ}(B:ℕ){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    {H:ListOutput n k×ListInput n k→ℝ≥0∞}(hH:Measurable H):
    (∫⁻z,H z∂actualListJointTransport B ρ κ)=
      ∫⁻i,∫⁻w,∫⁻x,∫⁻p,if (((i,w),x),p)∈listSampleLive B ρ
          then H (listSampleOutput B ρ (((i,w),x),p),i) else 0
          ∂wienerMeasure 1∂κ i∂renewalClockMeasure∂listInputReference n k := by
  classical
  let P(p:ListInputSample n k):ListOutput n k×ListInput n k:=(listSampleOutput B ρ p,listSampleInput p)
  have hP:Measurable P:=(listSampleOutput_measurable B hρ hρ3).prodMk listSampleInput_measurable
  let A:=listSampleLive (n:=n) (k:=k) B ρ
  have hA:MeasurableSet A:=listSampleLive_measurable B hρ (by linarith)
  let F:=A.indicator (H∘P)
  have hF:Measurable F:=(hH.comp hP).indicator hA
  unfold actualListJointTransport
  change (∫⁻z,H z∂Measure.map P ((listSampleMeasure κ).restrict A))=_
  rw [lintegral_map hH hP,←lintegral_indicator hA]
  change (∫⁻p,F p∂listSampleMeasure κ)=_
  let K:=liftedLocationKernel κ
  let J(v:(ListInput n k×RenewalPhase)×Spatial 1):ℝ≥0∞:=∫⁻p,F (v,p)∂wienerMeasure 1
  have hJ:Measurable J:=hF.lintegral_prod_right'
  let I(v:ListInput n k×RenewalPhase):ℝ≥0∞:=∫⁻x,J (v,x)∂K v
  have hI:Measurable I:=hJ.lintegral_kernel_prod_right'
  unfold listSampleMeasure
  rw [lintegral_prod _ hF.aemeasurable]
  change (∫⁻v,J v∂(((listInputReference n k)⊗ₘKernel.const _ renewalClockMeasure)⊗ₘK))=_
  rw [Measure.lintegral_compProd hJ]
  change (∫⁻v,I v∂((listInputReference n k)⊗ₘKernel.const _ renewalClockMeasure))=_
  rw [Measure.lintegral_compProd hI]
  unfold I J F K A P
  simp only [Kernel.const_apply,liftedLocationKernel,Kernel.comap_apply]
  rfl

end Caloric.Actual
