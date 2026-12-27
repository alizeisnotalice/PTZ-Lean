import Caloric.ActualRenewalFirstExperiment
import Caloric.ActualRenewalExperimentEdge

/-! Literal manuscript Lemma9 smaller FIRST chosen older index
coefficient. The older selected phase is closed at the original
start (adapted incoming density supported on all older closed).
The first newest-only contact explicitly omits that older phase,
so after fixing all external phase/path/uniform data its actual
length depends only on the selected initial past through the
sampled location. Combine actual accepted hazard and actual
newest-independent full-run discount ≤3√r_k/√r_i /27.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

theorem renewal_experiment_first_newly_open {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)
    (i:Fin (n+1))(hi:i.val<n)(w₀:RenewalPhase)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) f):
    let U:=renewalExperimentElapsed B a κ C x₀ n
    let r:=renewalListScale B a i.val
    let G:RenewalExperiment n→ℝ≥0∞:={v|U v≠⊤}.indicator (fun v=>f (renewalExperimentParam v))
    (∫⁻v,{v|¬renewalActualOpenAt (v.2.1/r) (v.1 i)∧
      renewalActualOpenAt ((v.2.1+(U v).toReal)/r) (v.1 i)}.indicator G v
      ∂renewalExperimentLaw n)≤
      ∫⁻v,G v*renewalHazardWeight ((U v).toReal/r)∂renewalExperimentLaw n:=by
  intro U r G
  let ν:=renewalOutsideLaw n
  let R:=renewalRestoreExperiment i
  let P:=renewalClockMeasure.prod ν
  let s₀:RenewalOutside n→ℝ:=fun e=>e.2.1
  let U':RenewalPhase×RenewalOutside n→ℝ≥0∞:=U∘R
  let T':RenewalPhase×RenewalOutside n→ℝ≥0∞:=fun _=>0
  let S':Fin 0→ RenewalPhase×RenewalOutside n→ℝ≥0∞:=Fin.elim0
  let F:RenewalPhase×RenewalOutside n→ℝ≥0∞:=fun v=>f (renewalExperimentParam (R v))
  have hr:0<r:=renewalListScale_pos hB ha i.val
  have hUM:Measurable U':=(renewalExperimentElapsed_measurable hB ha κ hC x₀ n).comp
    (renewalRestoreExperiment_measurable i)
  have hUP:∀e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>U' (w,e)):=fun e=>
    renewalExperimentElapsed_section_past hB ha κ hκ hC x₀ i e w₀ hi
  have hFM:Measurable F:=hf.comp ((renewalExperimentParam_measurable n).comp
    (renewalRestoreExperiment_measurable i))
  have hFP:∀e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>F (w,e)):=fun e=>
    renewalInputDensity_section_past _ _ f hfPast i e
  have h:=renewal_actual_chain_patch_hazard ν s₀ measurable_snd.fst hr S' T' U'
    (fun j=>Fin.elim0 j) measurable_const hUM (fun j=>Fin.elim0 j) (fun _=>measurable_const) hUP
    (fun j=>Fin.elim0 j) (fun _=>zero_le) (fun j=>Fin.elim0 j) (fun j=>Fin.elim0 j) F hFM hFP
  let G':RenewalPhase×RenewalOutside n→ℝ≥0∞:={v|U' v≠⊤}.indicator F
  have hFin:∀v,renewalElapsedFinite S' T' U' v↔U' v≠⊤:=by
    intro v
    simp [renewalElapsedFinite,S',T']
  have hAt:∀v,(R v).1 i=v.1:=fun v=>renewalInsertClock_same i v.2.1 v.1
  have hGG:∀v,G' v=G (R v):=fun v=>rfl
  have hBound:(∫⁻v,{v|¬renewalActualOpenAt (s₀ v.2/r) v.1∧
      renewalActualOpenAt ((s₀ v.2+(U' v).toReal)/r) v.1}.indicator G' v∂P)≤
      ∫⁻v,G' v*renewalHazardWeight ((U' v).toReal/r)∂P:=by
    have hWeight:{v:RenewalPhase×RenewalOutside n|
      renewalElapsedFinite S' T' U' v∧∀j:Fin 0,
        renewalActualOpenAt ((s₀ v.2+(S' j v).toReal)/r) v.1↔ (Fin.elim0 j : RenewalOutside n→Prop) v.2}={v|U' v≠⊤}:=by
      ext v;simp [hFin]
    dsimp only at h
    rw [hWeight] at h
    simpa only [T',ENNReal.toReal_zero,add_zero,sub_zero,G'] using h
  rw [renewalExperiment_section_integral i,renewalExperiment_section_integral i]
  have hLeft:(fun v:RenewalPhase×RenewalOutside n=>
      {v:RenewalExperiment n|¬renewalActualOpenAt (v.2.1/r) (v.1 i)∧
        renewalActualOpenAt ((v.2.1+(U v).toReal)/r) (v.1 i)}.indicator G (R v))=
    (fun v=>{v|¬renewalActualOpenAt (s₀ v.2/r) v.1∧
        renewalActualOpenAt ((s₀ v.2+(U' v).toReal)/r) v.1}.indicator G' v):=by
    funext v
    simp only [indicator_apply,mem_setOf_eq,hAt,hGG]
    rfl
  rw [hLeft]
  have hRight:(fun v:RenewalPhase×RenewalOutside n=>G (R v)*renewalHazardWeight ((U (R v)).toReal/r))=
    (fun v=>G' v*renewalHazardWeight ((U' v).toReal/r)):=by funext v;rw [hGG];rfl
  rw [hRight]
  exact hBound

/-- Actual smaller first chosen older edge, with the source
incoming support and true newest-independence/past conditions.
The earliest new hit must be finite to be recorded. No artificial
time-zero interpretation of an infinite hit is used. -/
theorem renewal_actual_experiment_first_choice {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) κ)
    (hκInd:renewalNewestIndependent (fun v=>κ v))
    {C:Set (Spatial 1)}(hC:IsClosed C){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (i:Fin (n+1))(hi:i.val<n)(w₀:RenewalPhase)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) f)
    (hfInd:renewalNewestIndependent f)
    (hClosed:∀w t,renewalActualOpenAt (t/renewalListScale B a i.val) (w i)→ f (w,t)=0)
    (hRatio:√(renewalListScale B a n)/√(renewalListScale B a i.val)≤1):
    let U:=renewalExperimentElapsed B a κ C x₀ n
    let rVec:Fin (n+1)→ℝ:=fun j=>renewalListScale B a j.val
    let F:RenewalExperiment n→ℝ≥0∞:=fun v=>f (renewalExperimentParam v)
    let G:RenewalExperiment n→ℝ≥0∞:={v|U v≠⊤}.indicator F
    (∫⁻v,{v|renewalChoosesOlder rVec v.1 (v.2.1+(U v).toReal) n i}.indicator G v
      ∂renewalExperimentLaw n)≤
      (ENNReal.ofReal (3*√(rVec (Fin.last n))/√(rVec i))/27)*∫⁻v,F v∂renewalExperimentLaw n:=by
  intro U rVec F G
  let r:=rVec i
  let H:=√r
  have hr:0<r:=renewalListScale_pos hB ha i.val
  have hH:0<H:=Real.sqrt_pos.2 hr
  have hHSq:H^2=r:=Real.sq_sqrt hr.le
  let A:Set (RenewalExperiment n):=
    {v|renewalChoosesOlder rVec v.1 (v.2.1+(U v).toReal) n i}
  let E:Set (RenewalExperiment n):=
    {v|¬renewalActualOpenAt (v.2.1/r) (v.1 i)∧
      renewalActualOpenAt ((v.2.1+(U v).toReal)/r) (v.1 i)}
  have hPoint:∀v,A.indicator G v ≤ E.indicator G v:=by
    intro v
    by_cases hA:v∈A
    · by_cases hO:renewalActualOpenAt (v.2.1/r) (v.1 i)
      · have hF:F v=0:=hClosed v.1 v.2.1 hO
        have hG:G v=0:=by
          unfold G
          by_cases h:U v≠⊤
          · rw [indicator_of_mem h,hF]
          · exact indicator_of_notMem h _
        rw [indicator_of_mem hA,hG]
        exact bot_le
      · have hE:v∈E:=⟨hO,hA.2.1⟩
        rw [indicator_of_mem hA,indicator_of_mem hE]
    · rw [indicator_of_notMem hA]
      exact bot_le
  have hHaz:=renewal_experiment_first_newly_open hB ha κ hκ hC x₀ i hi w₀ f hf hfPast
  have hRun:=renewal_experiment_first_hazard_bound hB ha κ hκInd hC hx₀ f hf hfInd hH hRatio w₀
  rw [hHSq] at hRun
  have hGle:∀v,G v ≤ F v:=fun v=>indicator_le_self _ _ _
  exact (lintegral_mono hPoint).trans (hHaz.trans
    ((lintegral_mono (fun v=>mul_le_mul_left (hGle v) _)).trans hRun))

end Caloric.Actual
