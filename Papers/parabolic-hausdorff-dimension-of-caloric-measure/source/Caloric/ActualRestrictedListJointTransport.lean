import Caloric.ActualRestrictedNormalizedColumnGlobal
import Caloric.ActualListJointTransport

/-! Genuinely selected output and location labels; true hitting law
uses exactly the selected compact carrier at all chronological times.
The inactive original groups are not part of the state space, measure,
location law, contact carrier or output. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

abbrev RestrictedListInput (n:ℕ)(E:Type*):=ClockOld n×(ℝ×E)
abbrev RestrictedListOutput (n:ℕ)(E:Type*):=ClockEnvironment n×(ℝ×E)
abbrev RestrictedListSample (n:ℕ)(E:Type*):=((RestrictedListInput n E×RenewalPhase)×Spatial 1)×SpatialPath 1

variable {E:Type*}[Fintype E][Nonempty E][MeasurableSpace E][DiscreteMeasurableSpace E]

def restrictedListInputReference (n:ℕ)(E:Type*)[Fintype E][MeasurableSpace E]:Measure (RestrictedListInput n E):=
  (oldClockMeasure n).prod (volume.prod Measure.count)

def restrictedListOutputReference (n:ℕ)(E:Type*)[Fintype E][MeasurableSpace E]:Measure (RestrictedListOutput n E):=
  ((oldClockMeasure n).prod renewalClockMeasure).prod (volume.prod Measure.count)

instance restrictedListInputReference_sigmaFinite (n:ℕ):SigmaFinite (restrictedListInputReference n E):=by
  unfold restrictedListInputReference;infer_instance
instance restrictedListOutputReference_sigmaFinite (n:ℕ):SigmaFinite (restrictedListOutputReference n E):=by
  unfold restrictedListOutputReference;infer_instance

def restrictedLiftedLocation {n:ℕ}(κ:Kernel (RestrictedListInput n E) (Spatial 1)):
    Kernel (RestrictedListInput n E×RenewalPhase) (Spatial 1):=κ.comap Prod.fst measurable_fst
instance restrictedLiftedLocation_markov {n:ℕ}(κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]:
    IsMarkovKernel (restrictedLiftedLocation κ):=by unfold restrictedLiftedLocation;infer_instance

def restrictedSampleMeasure {n:ℕ}(κ:Kernel (RestrictedListInput n E) (Spatial 1)):Measure (RestrictedListSample n E):=
  (((restrictedListInputReference n E)⊗ₘKernel.const _ renewalClockMeasure)⊗ₘrestrictedLiftedLocation κ).prod (wienerMeasure 1)

def restrictedSampleInput {n:ℕ}(p:RestrictedListSample n E):RestrictedListInput n E:=p.1.1.1
def restrictedSampleEnvironment {n:ℕ}(p:RestrictedListSample n E):ClockEnvironment n:=(p.1.1.1.1,p.1.1.2)
def restrictedSampleTime {n:ℕ}(p:RestrictedListSample n E):ℝ:=p.1.1.1.2.1
def restrictedSampleState {n:ℕ}(p:RestrictedListSample n E):SpaceTime 1:=(p.1.2,timeMake (restrictedSampleTime p))
def restrictedSamplePath {n:ℕ}(p:RestrictedListSample n E):SpatialPath 1:=p.2

lemma restrictedSampleInput_measurable {n:ℕ}:Measurable (restrictedSampleInput (E:=E) (n:=n)):=measurable_fst.fst.fst
lemma restrictedSampleEnvironment_measurable {n:ℕ}:Measurable (restrictedSampleEnvironment (E:=E) (n:=n)):=
  measurable_fst.fst.fst.fst.prodMk measurable_fst.fst.snd
lemma restrictedSampleTime_measurable {n:ℕ}:Measurable (restrictedSampleTime (E:=E) (n:=n)):=measurable_fst.fst.fst.snd.fst
lemma restrictedSampleState_measurable {n:ℕ}:Measurable (restrictedSampleState (E:=E) (n:=n)):=
  measurable_fst.snd.prodMk (continuous_timeMake.measurable.comp restrictedSampleTime_measurable)

def restrictedSampleExit {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ)(p:RestrictedListSample n E):ℝ≥0∞:=
  actualListExitTime G.carrier (normalizedListLength B (n+1)) (normalizedListOnset B (n+1))
    (listPhaseAssembly (restrictedSampleEnvironment p)) (restrictedSampleState p,restrictedSamplePath p)

def restrictedSampleContact {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ)(p:RestrictedListSample n E):SpaceTime 1:=
  actualListContactPoint G.carrier (normalizedListLength B (n+1)) (normalizedListOnset B (n+1))
    (listPhaseAssembly (restrictedSampleEnvironment p)) (restrictedSampleState p,restrictedSamplePath p)

def restrictedSampleClockPath {n:ℕ}(p:RestrictedListSample n E):ClockListPhase (n+1)×ListPathSample:=
  (listPhaseAssembly (restrictedSampleEnvironment p),(restrictedSampleState p,restrictedSamplePath p))

lemma restrictedSampleClockPath_measurable {n:ℕ}:Measurable (restrictedSampleClockPath (E:=E) (n:=n)) := by
  have hW:Measurable (fun p:RestrictedListSample n E=>listPhaseAssembly (restrictedSampleEnvironment p)):=
    (listPhaseAssembly_continuous n).measurable.comp restrictedSampleEnvironment_measurable
  have hS:Measurable (restrictedSampleState (E:=E) (n:=n)):=restrictedSampleState_measurable
  have hP:Measurable (restrictedSamplePath (E:=E) (n:=n)):=measurable_snd
  exact hW.prodMk (hS.prodMk hP)

lemma restrictedSampleExit_measurable {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ):
    Measurable (restrictedSampleExit (n:=n) G B) := by
  let T(w:ClockListPhase (n+1)×ListPathSample):=actualListExitTime G.carrier
    (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) w.1 w.2
  have hT:Measurable T:=actualListExitTime_joint_measurable G.carrier_compact.isClosed
    (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) (normalizedListOnset_continuous B (n+1))
  change Measurable (T∘restrictedSampleClockPath (E:=E) (n:=n))
  exact hT.comp restrictedSampleClockPath_measurable

lemma restrictedSampleContact_measurable {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ):
    Measurable (restrictedSampleContact (n:=n) G B) := by
  let T(w:ClockListPhase (n+1)×ListPathSample):=actualListContactPoint G.carrier
    (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) w.1 w.2
  have hT:Measurable T:=actualListContactPoint_joint_measurable G.carrier_compact.isClosed
    (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) (normalizedListOnset_continuous B (n+1))
  change Measurable (T∘restrictedSampleClockPath (E:=E) (n:=n))
  exact hT.comp restrictedSampleClockPath_measurable

def restrictedSampleLive {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ):Set (RestrictedListSample n E):=
  {p|renewalActualOpenAt (restrictedSampleTime p) (restrictedSampleEnvironment p).2∧restrictedSampleExit G B p≠⊤}

lemma restrictedSampleLive_measurable {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ):
    MeasurableSet (restrictedSampleLive (n:=n) G B) := by
  let W(p:RestrictedListSample n E):RenewalPhase×ℝ:=((restrictedSampleEnvironment p).2,restrictedSampleTime p)
  have hW:Measurable W:=(restrictedSampleEnvironment_measurable (E:=E) (n:=n)).snd.prodMk restrictedSampleTime_measurable
  have hOpen:MeasurableSet (W⁻¹'{v:RenewalPhase×ℝ|renewalActualOpenAt v.2 v.1}):=
    hW renewalActualOpenAt_joint_open.measurableSet
  have hT:Measurable (restrictedSampleExit (n:=n) G B):=restrictedSampleExit_measurable G B
  have hFinite:MeasurableSet {p:RestrictedListSample n E|restrictedSampleExit G B p≠⊤}:=
    (measurableSet_eq_fun hT measurable_const).compl
  exact hOpen.inter hFinite

def restrictedSampleOutput {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ)(p:RestrictedListSample n E):RestrictedListOutput n E:=
  (restrictedSampleEnvironment p,(restrictedSampleTime p+(restrictedSampleExit G B p).toReal,
      G.outputLabel (restrictedSampleContact G B p).1))

lemma restrictedSampleOutput_measurable {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ)(hρ:0<ρ)(hρ3:ρ≤1/3):
    Measurable (restrictedSampleOutput (n:=n) G B) := by
  have hW:Measurable (restrictedSampleEnvironment (E:=E) (n:=n)):=restrictedSampleEnvironment_measurable
  have hS:Measurable (restrictedSampleTime (E:=E) (n:=n)):=restrictedSampleTime_measurable
  have hT:Measurable (restrictedSampleExit (n:=n) G B):=restrictedSampleExit_measurable G B
  have hC:Measurable (restrictedSampleContact (n:=n) G B):=restrictedSampleContact_measurable G B
  have hL:Measurable G.outputLabel:=G.outputLabel_measurable hρ hρ3
  exact hW.prodMk ((hS.add (ENNReal.measurable_toReal.comp hT)).prodMk (hL.comp hC.fst))

def actualRestrictedListJointTransport {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ)
    (κ:Kernel (RestrictedListInput n E) (Spatial 1)):Measure (RestrictedListOutput n E×RestrictedListInput n E):=
  Measure.map (fun p=>(restrictedSampleOutput G B p,restrictedSampleInput p))
    ((restrictedSampleMeasure κ).restrict (restrictedSampleLive G B))

theorem actualRestrictedListJointTransport_integral {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ)
    (hρ:0<ρ)(hρ3:ρ≤1/3)(κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    {H:RestrictedListOutput n E×RestrictedListInput n E→ℝ≥0∞}(hH:Measurable H):
    (∫⁻z,H z∂actualRestrictedListJointTransport G B κ)=
      ∫⁻i,∫⁻w,∫⁻x,∫⁻p,if (((i,w),x),p)∈restrictedSampleLive G B then
        H (restrictedSampleOutput G B (((i,w),x),p),i) else 0
        ∂wienerMeasure 1∂κ i∂renewalClockMeasure∂restrictedListInputReference n E := by
  classical
  let P(p:RestrictedListSample n E):RestrictedListOutput n E×RestrictedListInput n E:=(restrictedSampleOutput G B p,restrictedSampleInput p)
  have hP:Measurable P:=(restrictedSampleOutput_measurable G B hρ hρ3).prodMk restrictedSampleInput_measurable
  let A:=restrictedSampleLive (n:=n) G B
  have hA:MeasurableSet A:=restrictedSampleLive_measurable G B
  let F:=A.indicator (H∘P)
  have hF:Measurable F:=(hH.comp hP).indicator hA
  unfold actualRestrictedListJointTransport
  change (∫⁻z,H z∂Measure.map P ((restrictedSampleMeasure κ).restrict A))=_
  rw [lintegral_map hH hP,←lintegral_indicator hA]
  change (∫⁻p,F p∂restrictedSampleMeasure κ)=_
  let K:=restrictedLiftedLocation κ
  let J(v:(RestrictedListInput n E×RenewalPhase)×Spatial 1):ℝ≥0∞:=∫⁻p,F (v,p)∂wienerMeasure 1
  have hJ:Measurable J:=hF.lintegral_prod_right'
  let I(v:RestrictedListInput n E×RenewalPhase):ℝ≥0∞:=∫⁻x,J (v,x)∂K v
  have hI:Measurable I:=hJ.lintegral_kernel_prod_right'
  unfold restrictedSampleMeasure
  rw [lintegral_prod _ hF.aemeasurable]
  change (∫⁻v,J v∂(((restrictedListInputReference n E)⊗ₘKernel.const _ renewalClockMeasure)⊗ₘK))=_
  rw [Measure.lintegral_compProd hJ]
  change (∫⁻v,I v∂((restrictedListInputReference n E)⊗ₘKernel.const _ renewalClockMeasure))=_
  rw [Measure.lintegral_compProd hI]
  unfold I J F K A P
  simp only [Kernel.const_apply,restrictedLiftedLocation,Kernel.comap_apply]
  rfl

end Caloric.Actual
