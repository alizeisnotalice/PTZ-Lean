import Caloric.ActualRenewalCompactRelease
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Genuine literal release-to-release subkernel for the source
arbitrary closed contact set C, in newest-level units. State is
actual time/position (t,x); a live release is x∈C and newest clock
open at t. Wait exactly the residual h, static first return to C
on the actual shifted path, and retain only if the next contact
is finite and newest clock is open there. This is a true measurable
subkernel; pointwise retry and cost now follow from the actual
compact-release estimates, not assumed abstract recurrence.
Source-only until checked. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 750000

abbrev RenewalReleaseState:=ℝ×Spatial 1
abbrev RenewalReleaseSample:=RenewalReleaseState×SpatialPath 1

def renewalReleaseLive (C:Set (Spatial 1))(w:RenewalPhase):Set RenewalReleaseState:=
  {s|s.2∈C∧renewalActualOpenAt s.1 w}

theorem renewalReleaseLive_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    MeasurableSet (renewalReleaseLive C w):=
  (measurable_snd hC.measurableSet).inter
    ((measurable_fst.prodMk (measurable_const:Measurable (fun _:RenewalReleaseState=>w)))
      renewalActualOpenAt_joint_measurable)

def renewalStateResidual (w:RenewalPhase)(s:RenewalReleaseState):ℝ≥0:=
  (renewalResidualOpen s.1 w).toNNReal

theorem renewalStateResidual_measurable (w:RenewalPhase):Measurable (renewalStateResidual w):=by
  let F:RenewalReleaseState→ℝ×RenewalPhase:=fun s=>(s.1,w)
  have hF:Measurable F:=measurable_fst.prodMk measurable_const
  let G:RenewalReleaseState→ℝ:=fun s=>renewalResidualOpen s.1 w
  have hG:Measurable G:=by
    change Measurable ((fun v:ℝ×RenewalPhase=>renewalResidualOpen v.1 v.2)∘F)
    exact renewalResidualOpen_joint_measurable.comp hF
  change Measurable (Real.toNNReal∘G)
  exact continuous_real_toNNReal.measurable.comp hG

theorem renewalStateResidual_exact {C:Set (Spatial 1)}{w:RenewalPhase}{s:RenewalReleaseState}
    (hs:s∈renewalReleaseLive C w):
    ((renewalStateResidual w s):ℝ)=renewalResidualOpen s.1 w:=by
  exact Real.coe_toNNReal _ (renewalResidualOpen_mem s.1 w hs.2).1.le

theorem renewalStateResidual_pos_le_one {C:Set (Spatial 1)}{w:RenewalPhase}{s:RenewalReleaseState}
    (hs:s∈renewalReleaseLive C w):
    0<renewalStateResidual w s∧renewalStateResidual w s≤1:=by
  have h:=renewalResidualOpen_mem s.1 w hs.2
  have he:=renewalStateResidual_exact hs
  constructor
  · exact_mod_cast (he.symm ▸ h.1)
  · exact_mod_cast (he.symm ▸ h.2.le)

/-- True closure pole on the actual leg path with state-dependent
initial position and observable physical residual length. -/
def renewalStateClosure (w:RenewalPhase)(v:RenewalReleaseSample):SpaceTime 1:=
  renewalReleasePole v.1.2 (renewalStateResidual w v.1) v.2

theorem renewalStateClosure_measurable (w:RenewalPhase):Measurable (renewalStateClosure w):=by
  unfold renewalStateClosure renewalReleasePole
  have hEval:Measurable (fun v:RenewalReleaseSample=>v.2 (renewalStateResidual w v.1)):=
    continuous_eval.measurable.comp (measurable_snd.prodMk ((renewalStateResidual_measurable w).comp measurable_fst))
  exact (measurable_fst.snd.add (hEval.const_smul (√(2:ℝ)))).prodMk measurable_const

def renewalStateShift (w:RenewalPhase)(v:RenewalReleaseSample):SpatialPath 1:=
  spatialPathShift (renewalStateResidual w v.1) v.2

theorem renewalStateShift_measurable (w:RenewalPhase):Measurable (renewalStateShift w):=
  (spatialPathShift_joint_continuous 1).measurable.comp
    (((renewalStateResidual_measurable w).comp measurable_fst).prodMk measurable_snd)

def renewalStateStaticReturn (C:Set (Spatial 1))(w:RenewalPhase)(v:RenewalReleaseSample):ℝ≥0∞:=
  renewalCompactReturnTime C (renewalStateClosure w v) (renewalStateShift w v)

theorem renewalStateStaticReturn_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    Measurable (renewalStateStaticReturn C w):=by
  let F:RenewalReleaseSample→SpaceTime 1×SpatialPath 1:=fun v=>(renewalStateClosure w v,renewalStateShift w v)
  have hF:Measurable F:=(renewalStateClosure_measurable w).prodMk (renewalStateShift_measurable w)
  change Measurable ((fun q:SpaceTime 1×SpatialPath 1=>renewalCompactReturnTime C q.1 q.2)∘F)
  exact (renewalCompactReturnTime_joint_measurable hC).comp hF

def renewalStateNext (C:Set (Spatial 1))(w:RenewalPhase)(v:RenewalReleaseSample):
    RenewalReleaseState:=
  (v.1.1+(renewalStateResidual w v.1:ℝ)+(renewalStateStaticReturn C w v).toReal,
    (trajectory .forward (renewalStateClosure w v) (renewalStateShift w v)
      (renewalStateStaticReturn C w v).toNNReal).1)

theorem renewalStateNext_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    Measurable (renewalStateNext C w):=by
  let R:RenewalReleaseSample→ℝ≥0∞:=renewalStateStaticReturn C w
  have hR:Measurable R:=renewalStateStaticReturn_measurable hC w
  let H:RenewalReleaseSample→ℝ≥0:=fun v=>renewalStateResidual w v.1
  have hH:Measurable H:=(renewalStateResidual_measurable w).comp measurable_fst
  let Hreal:RenewalReleaseSample→ℝ:=fun v=>(H v:ℝ)
  have hHreal:Measurable Hreal:=by
    change Measurable ((fun t:ℝ≥0=>(t:ℝ))∘H)
    exact NNReal.continuous_coe.measurable.comp hH
  let T₀:RenewalReleaseSample→ℝ:=fun v=>v.1.1
  have hT₀:Measurable T₀:=measurable_fst.fst
  let T:RenewalReleaseSample→ℝ:=T₀+Hreal+(ENNReal.toReal∘R)
  have hT:Measurable T:=(hT₀.add hHreal).add (ENNReal.measurable_toReal.comp hR)
  let F:RenewalReleaseSample→(SpaceTime 1×SpatialPath 1)×ℝ≥0:=fun v=>
    ((renewalStateClosure w v,renewalStateShift w v),(R v).toNNReal)
  have hF:Measurable F:=((renewalStateClosure_measurable w).prodMk (renewalStateShift_measurable w)).prodMk
    (ENNReal.measurable_toNNReal.comp hR)
  let G:((SpaceTime 1×SpatialPath 1)×ℝ≥0)→Spatial 1:=fun q=>(trajectory .forward q.1.1 q.1.2 q.2).1
  have hG:Measurable G:=(actual_trajectory_all_continuous .forward).measurable.fst
  let Y:=G∘F
  have hY:Measurable Y:=hG.comp hF
  change Measurable (fun v:RenewalReleaseSample=>(T v,Y v))
  exact hT.prodMk hY

def renewalStateContinue (C:Set (Spatial 1))(w:RenewalPhase):Set RenewalReleaseSample:=
  {v|v.1∈renewalReleaseLive C w∧renewalStateStaticReturn C w v≠⊤∧
    renewalActualOpenAt (renewalStateNext C w v).1 w}

theorem renewalStateContinue_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase):
    MeasurableSet (renewalStateContinue C w):=
  (measurable_fst (renewalReleaseLive_measurable hC w)).inter
    ((measurableSet_eq_fun (renewalStateStaticReturn_measurable hC w) measurable_const).compl.inter
      (((renewalStateNext_measurable hC w).fst.prodMk measurable_const)
        renewalActualOpenAt_joint_measurable))

theorem renewalStateContinue_next_live {C:Set (Spatial 1)}(hC:IsClosed C)
    {w:RenewalPhase}{v:RenewalReleaseSample}(hv:v∈renewalStateContinue C w):
    renewalStateNext C w v∈renewalReleaseLive C w:=by
  exact ⟨renewalCompactReturnTime_at_C hC _ _ hv.2.1,hv.2.2⟩

/-- Explicit actual renewal-clock dependent release subkernel. All
weights come from the fixed Wiener law restricted on a genuine
finite return event and true next open window. -/
def renewalCompactReleaseKernel (C:Set (Spatial 1))(hC:IsClosed C)(w:RenewalPhase):
    Kernel RenewalReleaseState RenewalReleaseState:=
  ((Kernel.id ×ₖ Kernel.const RenewalReleaseState (wienerMeasure 1)).restrict
    (renewalStateContinue_measurable hC w)).map (renewalStateNext C w)

instance (C:Set (Spatial 1))(hC:IsClosed C)(w:RenewalPhase):
    IsFiniteKernel (renewalCompactReleaseKernel C hC w):=by
  unfold renewalCompactReleaseKernel
  infer_instance

theorem renewalCompactReleaseKernel_apply {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState){B:Set RenewalReleaseState}(hB:MeasurableSet B):
    renewalCompactReleaseKernel C hC w s B=
      (wienerMeasure 1) {p|(s,p)∈renewalStateContinue C w∧renewalStateNext C w (s,p)∈B}:=by
  rw [renewalCompactReleaseKernel,Kernel.map_apply' _ (renewalStateNext_measurable hC w) s hB,
    Kernel.restrict_apply' _ _ _ ((renewalStateNext_measurable hC w) hB),
    Kernel.id_prod_apply' _ _ (((renewalStateNext_measurable hC w) hB).inter
      (renewalStateContinue_measurable hC w)),Kernel.const_apply]
  congr 1
  ext p
  exact and_comm

theorem renewalCompactReleaseKernel_support {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState):
    renewalCompactReleaseKernel C hC w s (renewalReleaseLive C w)ᶜ=0:=by
  rw [renewalCompactReleaseKernel_apply hC w s (renewalReleaseLive_measurable hC w).compl]
  have he:{p:SpatialPath 1|(s,p)∈renewalStateContinue C w∧
      renewalStateNext C w (s,p)∈(renewalReleaseLive C w)ᶜ}=∅:=by
    ext p
    constructor
    · rintro ⟨h1,h2⟩
      exact (h2 (renewalStateContinue_next_live hC h1)).elim
    · simp
  rw [he,measure_empty]

/-- Exact per-state retry bound, including zero mass for states
outside the actual live-release carrier. No independence of
successive retries asserted; restart uses true Markov frames. -/
theorem renewalCompactReleaseKernel_mass_bound {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState):
    renewalCompactReleaseKernel C hC w s univ≤1/7:=by
  rw [renewalCompactReleaseKernel_apply hC w s MeasurableSet.univ]
  by_cases hs:s∈renewalReleaseLive C w
  · have he:{p:SpatialPath 1|(s,p)∈renewalStateContinue C w∧
        renewalStateNext C w (s,p)∈univ}=
          renewalCompactReleaseAgain C w s.1 s.2 (renewalStateResidual w s):=by
      ext p
      simp only [mem_setOf_eq,mem_univ,and_true,renewalStateContinue,hs,true_and,
        renewalCompactReleaseAgain,renewalStateStaticReturn,renewalStateNext,
        renewalStateClosure,renewalStateShift,renewalCompactReleaseReturn]
    rw [he]
    exact renewalCompactReleaseAgain_bound hC hs.1 w s.1 hs.2 (renewalStateResidual_exact hs)
  · have he:{p:SpatialPath 1|(s,p)∈renewalStateContinue C w∧
        renewalStateNext C w (s,p)∈univ}=∅:=by
      ext p;simp [renewalStateContinue,hs]
    rw [he,measure_empty]
    exact bot_le

def renewalCompactReleaseCost (C:Set (Spatial 1))(w:RenewalPhase)(v:ℝ)
    (s:RenewalReleaseState):ℝ≥0∞:=
  (renewalReleaseLive C w).indicator (fun s=>
    ∫⁻p,ENNReal.ofReal (laplaceDefect (1/v) ((renewalStateResidual w s:ℝ≥0∞)+
      renewalStateStaticReturn C w (s,p))) ∂wienerMeasure 1) s

theorem renewalCompactReleaseCost_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(v:ℝ):Measurable (renewalCompactReleaseCost C w v):=by
  let H:RenewalReleaseSample→ℝ≥0∞:=fun z=>ENNReal.ofReal (laplaceDefect (1/v)
    ((renewalStateResidual w z.1:ℝ≥0∞)+renewalStateStaticReturn C w z))
  have hH:Measurable H:=ENNReal.measurable_ofReal.comp ((laplaceDefect_measurable _).comp
    ((ENNReal.continuous_coe.measurable.comp ((renewalStateResidual_measurable w).comp measurable_fst)).add
      (renewalStateStaticReturn_measurable hC w)))
  exact hH.lintegral_prod_right'.indicator (renewalReleaseLive_measurable hC w)

theorem renewalCompactReleaseCost_bound {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase){v:ℝ}(hv:0<v)(s:RenewalReleaseState):
    renewalCompactReleaseCost C w v s≤ENNReal.ofReal (v^2+(17/12:ℝ)*v):=by
  classical
  unfold renewalCompactReleaseCost
  by_cases hs:s∈renewalReleaseLive C w
  · rw [indicator_of_mem hs]
    let h:=renewalStateResidual w s
    have hLe:h≤1:=(renewalStateResidual_pos_le_one hs).2
    have hM:Measurable (fun p:SpatialPath 1=>laplaceDefect (1/v) ((h:ℝ≥0∞)+
        renewalCompactReleaseReturn C s.2 h p)):=
      (laplaceDefect_measurable _).comp (measurable_const.add
        (renewalCompactReleaseReturn_measurable hC s.2 h))
    have hI:Integrable (fun p:SpatialPath 1=>laplaceDefect (1/v) ((h:ℝ≥0∞)+
        renewalCompactReleaseReturn C s.2 h p)) (wienerMeasure 1):=
      Integrable.of_bound hM.aestronglyMeasurable 1 (ae_of_all _ fun p=>by
        rw [Real.norm_of_nonneg (laplaceDefect_nonneg _ _)];exact laplaceDefect_le_one _ _)
    change (∫⁻p,ENNReal.ofReal (laplaceDefect (1/v) ((h:ℝ≥0∞)+
      renewalCompactReleaseReturn C s.2 h p)) ∂wienerMeasure 1)≤_
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>laplaceDefect_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (renewalCompactRelease_defect_v hC hs.1 h hLe hv)
  · rw [indicator_of_notMem hs];exact bot_le

end Caloric.Actual
