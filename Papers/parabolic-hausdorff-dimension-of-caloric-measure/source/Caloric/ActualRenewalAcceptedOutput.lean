import Caloric.ActualRenewalFirstRun

/-! Exact original accepted hit OUTPUT, not merely delay bound.
The terminal time/location/any finite label test is the actual
continuous path first permitted contact. It equals the first
static closed return or the same path's continued release, with
the true full Markov frame. Geometric tail control identifies the
whole original output with its monotone release series. Specialize
C to the two representatives for manuscript Lemma6, or any compact
group union for Lemmas8–9. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

/-- An infinite static return cannot be followed by a finite
permitted contact, because the latter must be a static hit. -/
theorem renewalAcceptedRun_top_of_static_top {C:Set (Spatial 1)}(hC:IsClosed C)
    {w:RenewalPhase}{z:RenewalReleaseSample}(hz:z.1∈renewalReleaseLive C w)
    (htop:renewalStateStaticReturn C w z=⊤):
    renewalAcceptedRunTime C w z=⊤:=by
  let Ω:=renewalAcceptedDomain C w
  let h:=renewalStateResidual w z.1
  let zg:=trajectory .forward (renewalStateST z.1) z.2 h
  let q:=spatialPathShift h z.2
  have hΩ:=renewalAcceptedDomain_open hC w
  have hWait:=renewalAcceptedRun_wait_le hC hz
  have hSplit:=exitTime_restart_eq hΩ (renewalStateST z.1) z.2 h hWait
  have hS:renewalCompactReturnTime C zg q=renewalStateStaticReturn C w z:=by
    exact renewalCompactReturnTime_change_time C _ _ _ _
  have hMono:=exitTime_mono_domain (c:=.forward) (renewalCompactReturnDomain_open hC) hΩ
    (show renewalCompactReturnDomain C⊆Ω from fun _ h=>Or.inl h) zg q
  change renewalCompactReturnTime C zg q≤exitTime .forward Ω zg q at hMono
  rw [hS,htop] at hMono
  have hR:exitTime .forward Ω zg q=⊤:=top_le_iff.mp hMono
  change exitTime .forward Ω (renewalStateST z.1) z.2=⊤
  rw [hSplit,hR,add_top]

/-- Literal physical time/location of the true first permitted
contact. Value on τ=∞ is irrelevant: always restrict to finite exit. -/
def renewalAcceptedRecord (C:Set (Spatial 1))(w:RenewalPhase)(z:RenewalReleaseSample):
    RenewalReleaseState:=
  let y:=trajectory .forward (renewalStateST z.1) z.2 (renewalAcceptedRunTime C w z).toNNReal
  (timeValue y.2,y.1)

theorem renewalAcceptedRecord_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    Measurable (renewalAcceptedRecord C w):=by
  have hy:Measurable (fun z:RenewalReleaseSample=>trajectory .forward (renewalStateST z.1) z.2
      (renewalAcceptedRunTime C w z).toNNReal):=
    (actual_trajectory_all_continuous .forward).measurable.comp
      (((renewalStateST_measurable.comp measurable_fst).prodMk measurable_snd).prodMk
        (ENNReal.measurable_toNNReal.comp (renewalAcceptedRunTime_measurable hC w)))
  exact (continuous_timeValue.measurable.comp hy.snd).prodMk hy.fst

/-- At any live finite static step, finite exit of the original run
equals finite exit of the restarted run, and the terminal record
is the SAME physical state. This includes a closed next contact,
at which restarted first exit is zero. -/
theorem renewalAcceptedRecord_restart {C:Set (Spatial 1)}(hC:IsClosed C)
    {w:RenewalPhase}{z:RenewalReleaseSample}(hz:z.1∈renewalReleaseLive C w)
    (hf:renewalStateStaticReturn C w z≠⊤):
    (renewalAcceptedRunTime C w z≠⊤↔
      renewalAcceptedRunTime C w (renewalStateFutureFrame C w z)≠⊤)∧
    (renewalAcceptedRunTime C w z≠⊤ → renewalAcceptedRecord C w z=
      renewalAcceptedRecord C w (renewalStateFutureFrame C w z)):=by
  let h:=renewalStateResidual w z.1
  let r:ℝ≥0:=(renewalStateStaticReturn C w z).toNNReal
  let z' := renewalStateFutureFrame C w z
  let T := renewalAcceptedRunTime C w z
  let R := renewalAcceptedRunTime C w z'
  have hSplit:T=(h:ℝ≥0∞)+(r:ℝ≥0∞)+R:=by
    rw [show (r:ℝ≥0∞)=renewalStateStaticReturn C w z from ENNReal.coe_toNNReal hf]
    exact renewalAcceptedRun_split hC hz hf
  have hFin:T≠⊤↔R≠⊤:=by
    rw [hSplit,ENNReal.add_ne_top]
    simp
  refine ⟨hFin,?_⟩
  intro hT
  have hR:=hFin.mp hT
  have hElapsed:T.toNNReal=h+r+R.toNNReal:=by
    rw [hSplit,ENNReal.toNNReal_add (by simp) hR,ENNReal.toNNReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top]
    simp
  have hZ':trajectory .forward (renewalStateST z.1) z.2 (h+r)=renewalStateST z'.1:=by
    rw [actual_trajectory_restart]
    apply Prod.ext
    · rfl
    · change timeMake (z.1.1+(h:ℝ)+(r:ℝ))=
        timeMake (z.1.1+(h:ℝ)+(renewalStateStaticReturn C w z).toReal)
      rfl
  have hFuture:spatialPathShift (h+r) z.2=z'.2:=
    (renewalStateFuture_is_same_shift C w z).symm
  change (timeValue (trajectory .forward (renewalStateST z.1) z.2 T.toNNReal).2,
    (trajectory .forward (renewalStateST z.1) z.2 T.toNNReal).1)=
    (timeValue (trajectory .forward (renewalStateST z'.1) z'.2 R.toNNReal).2,
      (trajectory .forward (renewalStateST z'.1) z'.2 R.toNNReal).1)
  rw [hElapsed,actual_trajectory_restart,hZ',hFuture]

/-- At an actual closed next contact the true restarted contact
record equals the next state (zero future duration, true shifted
path starts at zero). -/
theorem renewalAcceptedRecord_closed_next {C:Set (Spatial 1)}(hC:IsClosed C)
    {w:RenewalPhase}{z:RenewalReleaseSample}
    (hf:renewalStateStaticReturn C w z≠⊤)
    (hc:¬renewalActualOpenAt (renewalStateNext C w z).1 w):
    renewalAcceptedRunTime C w (renewalStateFutureFrame C w z)=0∧
      renewalAcceptedRecord C w (renewalStateFutureFrame C w z)=renewalStateNext C w z:=by
  let s:=renewalStateNext C w z
  let p:=renewalStateFuture C w z
  have hx:s.2∈C:=renewalCompactReturnTime_at_C hC _ _ hf
  have hp:p 0=0:=renewalStateFuture_zero C w z
  have hZero:=renewalAcceptedRun_zero_if_closed hC (v:=(s,p)) hx hc hp
  refine ⟨hZero,?_⟩
  change renewalAcceptedRecord C w (s,p)=s
  unfold renewalAcceptedRecord
  rw [hZero,ENNReal.toNNReal_zero,trajectory_zero _ _ _ hp]
  simp [renewalStateST]

def renewalTerminalEvent (C:Set (Spatial 1))(w:RenewalPhase):Set RenewalReleaseSample:=
  {z|z.1∈renewalReleaseLive C w∧renewalStateStaticReturn C w z≠⊤∧
    ¬renewalActualOpenAt (renewalStateNext C w z).1 w}

theorem renewalTerminalEvent_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    MeasurableSet (renewalTerminalEvent C w):=
  (measurable_fst (renewalReleaseLive_measurable hC w)).inter
    ((measurableSet_eq_fun (renewalStateStaticReturn_measurable hC w) measurable_const).compl.inter
      ((((renewalStateNext_measurable hC w).fst.prodMk measurable_const)
        renewalActualOpenAt_joint_measurable)).compl)

def renewalLiveFiniteRun (C:Set (Spatial 1))(w:RenewalPhase):Set RenewalReleaseSample:=
  {z|z.1∈renewalReleaseLive C w∧renewalAcceptedRunTime C w z≠⊤}

theorem renewalLiveFiniteRun_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    MeasurableSet (renewalLiveFiniteRun C w):=
  (measurable_fst (renewalReleaseLive_measurable hC w)).inter
    (measurableSet_eq_fun (renewalAcceptedRunTime_measurable hC w) measurable_const).compl

def renewalLiveOutputTest (C:Set (Spatial 1))(w:RenewalPhase)
    (g:RenewalReleaseState→ℝ≥0∞)(z:RenewalReleaseSample):ℝ≥0∞:=
  (renewalLiveFiniteRun C w).indicator (g∘renewalAcceptedRecord C w) z

def renewalTerminalTest (C:Set (Spatial 1))(w:RenewalPhase)
    (g:RenewalReleaseState→ℝ≥0∞)(z:RenewalReleaseSample):ℝ≥0∞:=
  (renewalTerminalEvent C w).indicator (g∘renewalStateNext C w) z

theorem renewalLiveOutputTest_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase){g:RenewalReleaseState→ℝ≥0∞}(hg:Measurable g):
    Measurable (renewalLiveOutputTest C w g):=
  (hg.comp (renewalAcceptedRecord_measurable hC w)).indicator (renewalLiveFiniteRun_measurable hC w)

theorem renewalTerminalTest_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase){g:RenewalReleaseState→ℝ≥0∞}(hg:Measurable g):
    Measurable (renewalTerminalTest C w g):=
  (hg.comp (renewalStateNext_measurable hC w)).indicator (renewalTerminalEvent_measurable hC w)

/-- Exact one-step output identity for EVERY nonnegative test.
No boundedness or regularity of the test and no transition-model
identification is assumed. Independent future law comes later. -/
theorem renewalLiveOutputTest_split {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase)
    (g:RenewalReleaseState→ℝ≥0∞)(z:RenewalReleaseSample):
    renewalLiveOutputTest C w g z=renewalTerminalTest C w g z+
      (renewalStateContinue C w).indicator
        (fun z=>renewalLiveOutputTest C w g (renewalStateFutureFrame C w z)) z:=by
  classical
  by_cases hLive:z.1∈renewalReleaseLive C w
  · by_cases hStatic:renewalStateStaticReturn C w z=⊤
    · have hTop:=renewalAcceptedRun_top_of_static_top hC hLive hStatic
      have h1:z∉renewalLiveFiniteRun C w:=fun h=>h.2 hTop
      have h2:z∉renewalTerminalEvent C w:=fun h=>h.2.1 hStatic
      have h3:z∉renewalStateContinue C w:=fun h=>h.2.1 hStatic
      rw [renewalLiveOutputTest,renewalTerminalTest,indicator_of_notMem h1,
        indicator_of_notMem h2,indicator_of_notMem h3,add_zero]
    · have hRe:=renewalAcceptedRecord_restart hC hLive hStatic
      by_cases hOpen:renewalActualOpenAt (renewalStateNext C w z).1 w
      · have hT:z∉renewalTerminalEvent C w:=fun h=>h.2.2 hOpen
        have hC':z∈renewalStateContinue C w:=⟨hLive,hStatic,hOpen⟩
        have hLive':(renewalStateFutureFrame C w z).1∈renewalReleaseLive C w:=
          renewalStateContinue_next_live hC hC'
        rw [renewalTerminalTest,indicator_of_notMem hT,zero_add,indicator_of_mem hC']
        by_cases hFin:renewalAcceptedRunTime C w z≠⊤
        · rw [renewalLiveOutputTest,renewalLiveOutputTest,indicator_of_mem (show z∈renewalLiveFiniteRun C w from ⟨hLive,hFin⟩),
            indicator_of_mem (show renewalStateFutureFrame C w z∈renewalLiveFiniteRun C w from ⟨hLive',hRe.1.mp hFin⟩)]
          change g (renewalAcceptedRecord C w z)=g (renewalAcceptedRecord C w (renewalStateFutureFrame C w z))
          rw [hRe.2 hFin]
        · have h1:z∉renewalLiveFiniteRun C w:=fun h=>hFin h.2
          have h2:renewalStateFutureFrame C w z∉renewalLiveFiniteRun C w:=fun h=>hFin (hRe.1.mpr h.2)
          rw [renewalLiveOutputTest,renewalLiveOutputTest,indicator_of_notMem h1,indicator_of_notMem h2]
      · have hCont:z∉renewalStateContinue C w:=fun h=>hOpen h.2.2
        have hTerminal:z∈renewalTerminalEvent C w:=⟨hLive,hStatic,hOpen⟩
        have hRest:=renewalAcceptedRecord_closed_next hC hStatic hOpen
        have hFin:renewalAcceptedRunTime C w z≠⊤:=hRe.1.mpr (by rw [hRest.1];exact ENNReal.zero_ne_top)
        rw [renewalLiveOutputTest,renewalTerminalTest,indicator_of_mem (show z∈renewalLiveFiniteRun C w from ⟨hLive,hFin⟩),
          indicator_of_mem hTerminal,indicator_of_notMem hCont,add_zero]
        change g (renewalAcceptedRecord C w z)=g (renewalStateNext C w z)
        rw [hRe.2 hFin,hRest.2]
  · have h1:z∉renewalLiveFiniteRun C w:=fun h=>hLive h.1
    have h2:z∉renewalTerminalEvent C w:=fun h=>hLive h.1
    have h3:z∉renewalStateContinue C w:=fun h=>hLive h.1
    rw [renewalLiveOutputTest,renewalTerminalTest,indicator_of_notMem h1,
      indicator_of_notMem h2,indicator_of_notMem h3,add_zero]

/-- Actual terminal subkernel (a genuine finite return with next
clock CLOSED) paired with the previously constructed actual
continued-open subkernel. -/
def renewalCompactTerminalKernel (C:Set (Spatial 1))(hC:IsClosed C)(w:RenewalPhase):
    Kernel RenewalReleaseState RenewalReleaseState:=
  ((Kernel.id ×ₖ Kernel.const RenewalReleaseState (wienerMeasure 1)).restrict
    (renewalTerminalEvent_measurable hC w)).map (renewalStateNext C w)

instance (C:Set (Spatial 1))(hC:IsClosed C)(w:RenewalPhase):
    IsFiniteKernel (renewalCompactTerminalKernel C hC w):=by
  unfold renewalCompactTerminalKernel
  infer_instance

theorem renewalCompactTerminalKernel_apply {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState){B:Set RenewalReleaseState}(hB:MeasurableSet B):
    renewalCompactTerminalKernel C hC w s B=
      (wienerMeasure 1) {p|(s,p)∈renewalTerminalEvent C w∧renewalStateNext C w (s,p)∈B}:=by
  rw [renewalCompactTerminalKernel,Kernel.map_apply' _ (renewalStateNext_measurable hC w) s hB,
    Kernel.restrict_apply' _ _ _ ((renewalStateNext_measurable hC w) hB),
    Kernel.id_prod_apply' _ _ (((renewalStateNext_measurable hC w) hB).inter
      (renewalTerminalEvent_measurable hC w)),Kernel.const_apply]
  congr 1
  ext p
  exact and_comm


def renewalLiveOutputMeasure (C:Set (Spatial 1))(w:RenewalPhase)
    (μ:Measure RenewalReleaseState):Measure RenewalReleaseState:=
  Measure.map (renewalAcceptedRecord C w)
    ((μ.prod (wienerMeasure 1)).restrict (renewalLiveFiniteRun C w))

/-- Integral of each true output test equals its actual pushforward
integral. This holds also for unbounded nonnegative tests. -/
theorem renewalLiveOutputMeasure_integral {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(μ:Measure RenewalReleaseState){g:RenewalReleaseState→ℝ≥0∞}(hg:Measurable g):
    (∫⁻s,g s∂renewalLiveOutputMeasure C w μ)=
      ∫⁻z,renewalLiveOutputTest C w g z∂μ.prod (wienerMeasure 1):=by
  unfold renewalLiveOutputMeasure renewalLiveOutputTest
  rw [lintegral_map hg (renewalAcceptedRecord_measurable hC w),lintegral_indicator (renewalLiveFiniteRun_measurable hC w)]
  rfl

theorem renewalLiveOutputMeasure_mass_bound {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(μ:Measure RenewalReleaseState):
    renewalLiveOutputMeasure C w μ univ≤μ univ:=by
  rw [renewalLiveOutputMeasure,Measure.map_apply (renewalAcceptedRecord_measurable hC w) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ]
  refine (measure_mono (subset_univ _)).trans_eq ?_
  rw [←univ_prod_univ,Measure.prod_prod,show (wienerMeasure 1) univ=1 from measure_univ,mul_one]

theorem renewalTerminalMeasure_eq_bind {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(μ:Measure RenewalReleaseState):
    Measure.map (renewalStateNext C w)
      ((μ.prod (wienerMeasure 1)).restrict (renewalTerminalEvent C w))=
        μ.bind (renewalCompactTerminalKernel C hC w):=by
  have hK:=Kernel.measurable (renewalCompactTerminalKernel C hC w)
  ext B hB
  have hM:=renewalStateNext_measurable hC w
  rw [Measure.map_apply hM hB,Measure.restrict_apply (hM hB),
    Measure.prod_apply ((hM hB).inter (renewalTerminalEvent_measurable hC w)),
    Measure.bind_apply hB hK.aemeasurable]
  apply lintegral_congr
  intro s
  rw [renewalCompactTerminalKernel_apply hC w s hB]
  congr 1
  ext p
  exact and_comm

/-- Exact actual measure decomposition. Both sides are actual
time/location laws of the original accepted first hit, not selected
conditional densities defined via a guessed renewal series. -/
theorem renewalLiveOutputMeasure_step {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(μ:Measure RenewalReleaseState):
    renewalLiveOutputMeasure C w μ=
      μ.bind (renewalCompactTerminalKernel C hC w)+
      renewalLiveOutputMeasure C w (μ.bind (renewalCompactReleaseKernel C hC w)):=by
  let P:=wienerMeasure 1
  let K:=renewalCompactReleaseKernel C hC w
  let L:=renewalCompactTerminalKernel C hC w
  let F:=renewalStateFutureFrame C w
  let A:=renewalStateContinue C w
  have hF:=renewalStateFutureFrame_measurable hC w
  have hA:=renewalStateContinue_measurable hC w
  have hLaw:Measure.map F ((μ.prod P).restrict A)=(μ.bind K).prod P:=
    actual_state_future_bind μ P K (Kernel.measurable K) F hF hA
      (fun s=>renewalCompactReleaseFrame_law hC w s)
  ext B hB
  let g:RenewalReleaseState→ℝ≥0∞:=B.indicator (fun _=>1)
  have hg:Measurable g:=measurable_const.indicator hB
  have hTest (ν:Measure RenewalReleaseState):(∫⁻s,g s∂ν)=ν B:=by
    rw [lintegral_indicator_const hB,one_mul]
  have h0:=renewalLiveOutputMeasure_integral hC w μ hg
  have h1:=renewalLiveOutputMeasure_integral hC w (μ.bind K) hg
  rw [hTest] at h0 h1
  have hTerm:(∫⁻z,renewalTerminalTest C w g z∂μ.prod P)=
      (μ.bind L) B:=by
    unfold renewalTerminalTest
    rw [lintegral_indicator (renewalTerminalEvent_measurable hC w)]
    change (∫⁻z,g (renewalStateNext C w z)∂(μ.prod P).restrict (renewalTerminalEvent C w))=(μ.bind L) B
    rw [←lintegral_map hg (renewalStateNext_measurable hC w),
      renewalTerminalMeasure_eq_bind hC w μ,hTest]
  have hNext:(∫⁻z,A.indicator
      (fun z=>renewalLiveOutputTest C w g (F z)) z∂μ.prod P)=
      renewalLiveOutputMeasure C w (μ.bind K) B:=by
    rw [lintegral_indicator hA,←lintegral_map (renewalLiveOutputTest_measurable hC w hg) hF,
      hLaw,←h1]
  rw [Measure.add_apply,h0]
  change (∫⁻z,renewalLiveOutputTest C w g z∂μ.prod P)=
    (μ.bind L) B+renewalLiveOutputMeasure C w (μ.bind K) B
  rw [show (fun z=>renewalLiveOutputTest C w g z)=(fun z=>
      renewalTerminalTest C w g z+A.indicator (fun z=>renewalLiveOutputTest C w g (F z)) z)
      from funext (renewalLiveOutputTest_split hC w g)]
  rw [lintegral_add_left (renewalTerminalTest_measurable hC w hg),hTerm,hNext]

/-- Exact expansion after n releases, including the remaining
true accepted-output measure. -/
theorem renewalLiveOutputMeasure_finite_series {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(μ:Measure RenewalReleaseState)(B:Set RenewalReleaseState):
    ∀n:ℕ,renewalLiveOutputMeasure C w μ B=
      (∑j∈Finset.range n,((iterateSubkernel (renewalCompactReleaseKernel C hC w) μ j).bind
        (renewalCompactTerminalKernel C hC w)) B)+
      renewalLiveOutputMeasure C w (iterateSubkernel (renewalCompactReleaseKernel C hC w) μ n) B:=by
  intro n
  induction n with
  | zero=>simp [iterateSubkernel_zero]
  | succ n ih=>
    rw [Finset.sum_range_succ,iterateSubkernel_succ,add_assoc]
    refine ih.trans ?_
    congr 1
    rw [renewalLiveOutputMeasure_step hC w,Measure.add_apply]

/-- Full monotone renewal series equals the original actual output
measure for every finite initial time/location law.
No condition on eventual output density is needed for the identity. -/
theorem renewalLiveOutputMeasure_series {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(μ:Measure RenewalReleaseState)[IsFiniteMeasure μ]:
    renewalLiveOutputMeasure C w μ=
      Measure.sum (fun j:ℕ=>(iterateSubkernel (renewalCompactReleaseKernel C hC w) μ j).bind
        (renewalCompactTerminalKernel C hC w)):=by
  let K:=renewalCompactReleaseKernel C hC w
  let L:=renewalCompactTerminalKernel C hC w
  let M:=iterateSubkernel K μ
  have hM:Tendsto (fun n:ℕ=>(M n) univ) atTop (𝓝 0):=
    actual_subkernel_survival_zero K (Kernel.measurable K) μ (measure_lt_top _ _) (by norm_num)
      (renewalCompactReleaseKernel_mass_bound hC w)
  ext B hB
  have hR:Tendsto (fun n:ℕ=>renewalLiveOutputMeasure C w (M n) B) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM
    · exact Eventually.of_forall (fun _=>bot_le)
    · exact Eventually.of_forall (fun n=>(measure_mono (subset_univ B)).trans
        (renewalLiveOutputMeasure_mass_bound hC w (M n)))
  let f (j:ℕ):ℝ≥0∞:=((M j).bind L) B
  have hS:Tendsto (fun n:ℕ=>∑j∈Finset.range n,f j) atTop (𝓝 (∑'j,f j)):=
    CompleteLattice.summable.hasSum.tendsto_sum_nat
  have hSum:Tendsto (fun n:ℕ=>(∑j∈Finset.range n,f j)+renewalLiveOutputMeasure C w (M n) B)
      atTop (𝓝 (∑'j,f j)):=by
    simpa only [add_zero] using hS.add hR
  have hEq:(fun n:ℕ=>(∑j∈Finset.range n,f j)+renewalLiveOutputMeasure C w (M n) B)=
      (fun _=>renewalLiveOutputMeasure C w μ B):=funext
    (fun n=>(renewalLiveOutputMeasure_finite_series hC w μ B n).symm)
  rw [hEq] at hSum
  rw [Measure.sum_apply _ hB]
  exact tendsto_nhds_unique tendsto_const_nhds hSum

/-- Literal full nonnegative output test series, including arbitrary
Borel functions of the output time and a measurable finite label
(e.g. compose g with the two-representative label map). -/
theorem renewalLiveOutputTest_series {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(μ:Measure RenewalReleaseState)[IsFiniteMeasure μ]
    {g:RenewalReleaseState→ℝ≥0∞}(hg:Measurable g):
    (∫⁻z,renewalLiveOutputTest C w g z∂μ.prod (wienerMeasure 1))=
      ∑'j:ℕ,∫⁻s,g s∂((iterateSubkernel (renewalCompactReleaseKernel C hC w) μ j).bind
        (renewalCompactTerminalKernel C hC w)):=by
  rw [←renewalLiveOutputMeasure_integral hC w μ hg,
    renewalLiveOutputMeasure_series hC w μ,lintegral_sum_measure]


def renewalClosedStarts (w:RenewalPhase):Set RenewalReleaseState:=
  {s|¬renewalActualOpenAt s.1 w}

theorem renewalClosedStarts_measurable (w:RenewalPhase):MeasurableSet (renewalClosedStarts w):=
  ((measurable_fst.prodMk (measurable_const:Measurable (fun _:RenewalReleaseState=>w)))
    renewalActualOpenAt_joint_measurable).compl

def renewalFullFiniteRun (C:Set (Spatial 1))(w:RenewalPhase):Set RenewalReleaseSample:=
  {z|renewalAcceptedRunTime C w z≠⊤}

theorem renewalFullFiniteRun_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    MeasurableSet (renewalFullFiniteRun C w):=
  (measurableSet_eq_fun (renewalAcceptedRunTime_measurable hC w) measurable_const).compl

def renewalFullOutputMeasure (C:Set (Spatial 1))(w:RenewalPhase)
    (μ:Measure RenewalReleaseState):Measure RenewalReleaseState:=
  Measure.map (renewalAcceptedRecord C w)
    ((μ.prod (wienerMeasure 1)).restrict (renewalFullFiniteRun C w))

/-- Actual closed-start accepted record is immediate, exactly the
physical incoming location and time, on every genuine Wiener path. -/
theorem renewalAcceptedRecord_at_closed {C:Set (Spatial 1)}(hC:IsClosed C)
    {w:RenewalPhase}{z:RenewalReleaseSample}(hx:z.1.2∈C)
    (hc:z.1∈renewalClosedStarts w)(hp:z.2 0=0):
    z∈renewalFullFiniteRun C w∧renewalAcceptedRecord C w z=z.1:=by
  have h0:=renewalAcceptedRun_zero_if_closed hC hx hc hp
  refine ⟨by change renewalAcceptedRunTime C w z≠⊤;rw [h0];exact ENNReal.zero_ne_top,?_⟩
  unfold renewalAcceptedRecord
  rw [h0,ENNReal.toNNReal_zero,trajectory_zero _ _ _ hp]
  simp [renewalStateST]

/-- Exact original full accepted output law. Closed starts retain
the incoming time/label, while actual initially-open starts use
the genuine selected continuation and terminal kernels. Applies
to singular spatial input measures and arbitrary time laws. -/
theorem renewalFullOutputMeasure_split {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(μ:Measure RenewalReleaseState)[IsFiniteMeasure μ]
    (hSupp:∀ᵐs∂μ,s.2∈C):
    renewalFullOutputMeasure C w μ=μ.restrict (renewalClosedStarts w)+
      renewalLiveOutputMeasure C w μ:=by
  let P:=wienerMeasure 1
  let R:=μ.prod P
  let A:=renewalFullFiniteRun C w
  let B:=renewalLiveFiniteRun C w
  let Z:=renewalClosedStarts w
  let F:=renewalAcceptedRecord C w
  have hA:=renewalFullFiniteRun_measurable hC w
  have hB:=renewalLiveFiniteRun_measurable hC w
  have hZ:=renewalClosedStarts_measurable w
  have hF:=renewalAcceptedRecord_measurable hC w
  have hAE:∀ᵐz∂R,z.1.2∈C∧z.2 0=0:=by
    have hm:MeasurableSet {z:RenewalReleaseSample|z.1.2∈C∧z.2 0=0}:=
      (measurable_fst.snd hC.measurableSet).inter
        (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd) measurable_const)
    exact (Measure.ae_prod_iff_ae_ae hm).mpr (hSupp.mono (fun s hs=>
      (wiener_zero_ae (wienerLaw_actual 1)).mono (fun p hp=>⟨hs,hp⟩)))
  ext E hE
  let V:Set RenewalReleaseSample:=F ⁻¹' E
  let W:Set RenewalReleaseSample:=Prod.fst ⁻¹' (Z∩E)
  have hV:MeasurableSet V:=hF hE
  have hW:MeasurableSet W:=measurable_fst (hZ.inter hE)
  have he:(V∩A)=ᵐ[R] ((V∩B)∪W):=by
    filter_upwards [hAE] with z hz
    change (z∈V∩A↔z∈(V∩B)∪W)
    by_cases hc:z.1∈Z
    · have hRecord:=renewalAcceptedRecord_at_closed hC hz.1 hc hz.2
      have hNot:z∉B:=fun hb=>hc hb.1.2
      change (F z∈E∧z∈A)↔((F z∈E∧z∈B)∨(z.1∈Z∧z.1∈E))
      rw [show F z=z.1 from hRecord.2]
      simp [show z∈A from hRecord.1,hNot,hc]
    · have ho:renewalActualOpenAt z.1.1 w:=Classical.not_not.mp hc
      have hEq:z∈B↔z∈A:=by
        change ((z.1.2∈C∧renewalActualOpenAt z.1.1 w)∧renewalAcceptedRunTime C w z≠⊤)↔_
        simp [hz.1,ho,A,renewalFullFiniteRun]
      change (F z∈E∧z∈A)↔((F z∈E∧z∈B)∨(z.1∈Z∧z.1∈E))
      simp [hEq,hc]
  have hDis:Disjoint (V∩B) W:=by
    apply Set.disjoint_left.mpr
    intro z hz hw
    exact hw.1 hz.2.1.2
  have hWmass:R W=μ.restrict Z E:=by
    have he:W=(Z∩E)×ˢ (univ:Set (SpatialPath 1)):=by ext z;simp [W]
    rw [he,Measure.prod_prod,measure_univ,mul_one,Measure.restrict_apply hE,inter_comm]
  change Measure.map F (R.restrict A) E=
    (μ.restrict Z+Measure.map F (R.restrict B)) E
  rw [Measure.map_apply hF hE,Measure.restrict_apply hV,Measure.add_apply,
    Measure.map_apply hF hE,Measure.restrict_apply hV]
  change R (V∩A)=μ.restrict Z E+R (V∩B)
  rw [measure_congr he,measure_union hDis hW,hWmass,add_comm]

/-- Full original time/location law as immediate (closed run) plus
the monotone series of real terminal returns along open-run legs. -/
theorem renewalFullOutputMeasure_series {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(μ:Measure RenewalReleaseState)[IsFiniteMeasure μ]
    (hSupp:∀ᵐs∂μ,s.2∈C):
    renewalFullOutputMeasure C w μ=μ.restrict (renewalClosedStarts w)+
      Measure.sum (fun j:ℕ=>(iterateSubkernel (renewalCompactReleaseKernel C hC w) μ j).bind
        (renewalCompactTerminalKernel C hC w)):=by
  rw [renewalFullOutputMeasure_split hC w μ hSupp,renewalLiveOutputMeasure_series hC w μ]

end Caloric.Actual
