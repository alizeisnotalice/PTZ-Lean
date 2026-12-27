import Caloric.ActualRenewalIncomingSample
import Caloric.ActualRenewalChainChoice

/-! Actual experiment-level older-clock edge hazard for a prescribed
decreasing-index history. The chosen older phase is split off from
the genuine product environment. All earlier tested tails omit
it; their physical times are initially known sectionwise after
sampling the actual singular incoming location. Each previous
choice factors into Borel external clock tests and a true elapsed
closed-status test of this selected older phase. The source edge
hazard is then the exact actual exponentially discounted duration.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

/-- Genuine Borel source choice at a time, with the selected older
clock omitted from the earlier closed-tests. -/
theorem renewalChoosesExternal_measurable {n:ℕ}
    (r:Fin n→ℝ)(m:ℕ)(ℓ i:Fin n):
    MeasurableSet {v:RenewalFamily n×ℝ|renewalChoosesExternal r v.1 v.2 m ℓ i}:=by
  let A:Set (RenewalFamily n×ℝ):={v|renewalActualOpenAt (v.2/r ℓ) (v.1 ℓ)}
  let B (j:Fin n):Set (RenewalFamily n×ℝ):=
    {v|¬renewalActualOpenAt (v.2/r j) (v.1 j)}
  have hMeas (j:Fin n):Measurable (fun v:RenewalFamily n×ℝ=>(v.2/r j,v.1 j)):=
    (measurable_snd.div_const (r j)).prodMk ((measurable_pi_apply j).comp measurable_fst)
  have hA:MeasurableSet A:=(hMeas ℓ) renewalActualOpenAt_joint_measurable
  have hB:∀j,MeasurableSet (B j):=fun j=>((hMeas j) renewalActualOpenAt_joint_measurable).compl
  have he:{v:RenewalFamily n×ℝ|renewalChoosesExternal r v.1 v.2 m ℓ i}=
    {v|(ℓ:ℕ)<m}∩(A∩⋂j∈{j:Fin n|(j:ℕ)<(ℓ:ℕ)∧j≠i},B j):=by
    ext v
    simp [renewalChoosesExternal,A,B,and_assoc,and_imp]
  rw [he]
  exact (MeasurableSet.const _).inter (hA.inter (MeasurableSet.biInter (to_countable _) (fun j _=>hB j)))

/-- Full selected experiment history functions. The finite earlier
list indices M are all ≥previous launch m₀, and all selected older
indices I are >i. Finite failure is treated by the exact initial-
past-known patch receiver. -/
def renewalExperimentPrefixWeight {n J:ℕ}
    (B:ℕ)(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(M:Fin J→ℕ)(I:Fin J→ Fin (n+1))
    (f:RenewalIncomingParam n→ℝ≥0∞)
    (v:RenewalExperiment n):ℝ≥0∞:=
  {v|∀j,renewalChoosesOlder (fun i=>renewalListScale B a i.val) v.1
    (v.2.1+(renewalExperimentElapsed B a κ C x₀ (M j) v).toReal) (M j) (I j)}.indicator
      (fun v=>f (renewalExperimentParam v)) v

/-- Exact actual experiment finite-status edge: integrate the
picked-old-clock newly-open test over the actual independent
phase product and arbitrary adapted incoming density. The
right-hand side is the reached prefix weight times the exact
physical delay hazard. No conditional uniform run bound assumed.
The selected next-list index m₁ remains above i. -/
theorem renewal_actual_experiment_edge_hazard {n J B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)
    (i:Fin (n+1))(w₀:RenewalPhase){m₀ m₁:ℕ}(hi:i.val<m₁)(hm:m₁ ≤ m₀)
    (M:Fin J→ℕ)(I:Fin J→ Fin (n+1))
    (hM:∀j,m₀ ≤ M j)(hI:∀j,i.val<(I j).val)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) f):
    let S:Fin J→ RenewalExperiment n→ℝ≥0∞:=fun j=>renewalExperimentElapsed B a κ C x₀ (M j)
    let T:=renewalExperimentElapsed B a κ C x₀ m₀
    let U:=renewalExperimentElapsed B a κ C x₀ m₁
    let G:RenewalExperiment n→ℝ≥0∞:={v|renewalElapsedFinite S T U v}.indicator
      (renewalExperimentPrefixWeight B a κ C x₀ M I f)
    let r:=renewalListScale B a i.val
    (∫⁻v,{v|¬renewalActualOpenAt ((v.2.1+(T v).toReal)/r) (v.1 i)∧
      renewalActualOpenAt ((v.2.1+(U v).toReal)/r) (v.1 i)}.indicator G v
      ∂renewalExperimentLaw n)≤
      ∫⁻v,G v*renewalHazardWeight (((U v).toReal-(T v).toReal)/r)∂renewalExperimentLaw n:=by
  intro S T U G r
  let ν:=renewalOutsideLaw n
  let R:=renewalRestoreExperiment i
  let P:=renewalClockMeasure.prod ν
  let s₀:RenewalOutside n→ℝ:=fun e=>e.2.1
  let rVec:Fin (n+1)→ℝ:=fun j=>renewalListScale B a j.val
  let S' (j:Fin J):RenewalPhase×RenewalOutside n→ℝ≥0∞:=S j∘R
  let T':RenewalPhase×RenewalOutside n→ℝ≥0∞:=T∘R
  let U':RenewalPhase×RenewalOutside n→ℝ≥0∞:=U∘R
  let extEnv (v:RenewalPhase×RenewalOutside n):RenewalFamily (n+1):=
    renewalInsertClock i v.2.1 w₀
  let extGood:Set (RenewalPhase×RenewalOutside n):=
    {v|∀j,renewalChoosesExternal rVec (extEnv v) (s₀ v.2+(S' j v).toReal) (M j) (I j) i}
  let F:RenewalPhase×RenewalOutside n→ℝ≥0∞:=extGood.indicator (fun v=>f (renewalExperimentParam (R v)))
  have hr:0<r:=renewalListScale_pos hB ha i.val
  have hR:=renewalRestoreExperiment_measurable i
  have hs₀:Measurable s₀:=measurable_snd.fst
  have hSM:∀j,Measurable (S' j):=fun j=>
    (renewalExperimentElapsed_measurable hB ha κ hC x₀ (M j)).comp hR
  have hTM:Measurable T':=(renewalExperimentElapsed_measurable hB ha κ hC x₀ m₀).comp hR
  have hUM:Measurable U':=(renewalExperimentElapsed_measurable hB ha κ hC x₀ m₁).comp hR
  have hSP:∀j e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>S' j (w,e)):=fun j e=>
    renewalExperimentElapsed_section_past hB ha κ hκ hC x₀ i e w₀ (hi.trans_le (hm.trans (hM j)))
  have hTP:∀e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>T' (w,e)):=fun e=>
    renewalExperimentElapsed_section_past hB ha κ hκ hC x₀ i e w₀ (hi.trans_le hm)
  have hUP:∀e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>U' (w,e)):=fun e=>
    renewalExperimentElapsed_section_past hB ha κ hκ hC x₀ i e w₀ hi
  have hLe:∀j v,S' j v ≤ T' v:=fun j v=>renewalExperimentElapsed_nested hB ha κ hC x₀ (hM j) _
  have hUp:∀v,T' v ≤ U' v:=fun v=>renewalExperimentElapsed_nested hB ha κ hC x₀ hm _
  have hExtM:Measurable extEnv:=(renewalInsertClock_joint_measurable i).comp
    (measurable_const.prodMk measurable_snd.fst)
  have hExtGood:MeasurableSet extGood:=by
    have he:extGood=⋂j:Fin J,{v|renewalChoosesExternal rVec (extEnv v)
        (s₀ v.2+(S' j v).toReal) (M j) (I j) i}:=by ext v;simp [extGood]
    rw [he]
    exact MeasurableSet.iInter (fun j=>(hExtM.prodMk
      ((hs₀.comp measurable_snd).add (ENNReal.measurable_toReal.comp (hSM j))))
      (renewalChoosesExternal_measurable rVec (M j) (I j) i))
  have hFM:Measurable F:=(hf.comp ((renewalExperimentParam_measurable n).comp hR)).indicator hExtGood
  have hFP:∀e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>F (w,e)):=by
    intro e
    let Ext:Set RenewalPhase:={w|(w,e)∈extGood}
    have hExt:MeasurableSet[renewalPastFiltration (s₀ e/r)] Ext:=by
      have he:Ext=⋂j:Fin J,{w|renewalChoosesExternal rVec (extEnv (w,e))
          (s₀ e+(S' j (w,e)).toReal) (M j) (I j) i}:=by ext w;simp [Ext,extGood]
      rw [he]
      apply MeasurableSet.iInter
      intro j
      have hExtConst:Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>extEnv (w,e)):=by
        change Measurable[renewalPastFiltration (s₀ e/r)] (fun _:RenewalPhase=>renewalInsertClock i e.1 w₀)
        exact measurable_const
      exact (hExtConst.prodMk (measurable_const.add (ENNReal.measurable_toReal.comp (hSP j e))))
        (renewalChoosesExternal_measurable rVec (M j) (I j) i)
    change Measurable[renewalPastFiltration (s₀ e/r)]
      (Ext.indicator (fun w=>f (renewalExperimentParam (R (w,e)))))
    exact (renewalInputDensity_section_past _ _ f hfPast i e).indicator hExt
  have hHaz:=renewal_actual_chain_patch_hazard ν s₀ hs₀ hr S' T' U' hSM hTM hUM hSP hTP hUP
    hLe hUp (fun _ _=>False) (fun _=>MeasurableSet.empty) F hFM hFP
  let G':RenewalPhase×RenewalOutside n→ℝ≥0∞:=
    {v|renewalElapsedFinite S' T' U' v∧
      ∀j,renewalActualOpenAt ((s₀ v.2+(S' j v).toReal)/r) v.1↔False}.indicator F
  have hGG:∀v,G' v=G (R v):=by
    intro v
    have hSame:∀j,j≠i→(R v).1 j=extEnv v j:=by
      intro j hj
      obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
      exact (renewalInsertClock_other i v.2.1 v.1 k).trans
        (renewalInsertClock_other i v.2.1 w₀ k).symm
    have hAt:(R v).1 i=v.1:=renewalInsertClock_same i v.2.1 v.1
    have hTimes:∀j,s₀ v.2+(S' j v).toReal=(R v).2.1+(S j (R v)).toReal:=fun _=>rfl
    have he:(∀j,renewalChoosesOlder rVec (R v).1
        (s₀ v.2+(S' j v).toReal) (M j) (I j))↔
      (v∈extGood∧∀j,¬renewalActualOpenAt ((s₀ v.2+(S' j v).toReal)/r) v.1):=by
      rw [renewalChain_prefix_factor rVec (R v).1 (extEnv v) i hSame I hI M
        (fun j=>s₀ v.2+(S' j v).toReal)]
      simp only [extGood,mem_setOf_eq,hAt,rVec,r]
    have hFin:renewalElapsedFinite S' T' U' v↔renewalElapsedFinite S T U (R v):=Iff.rfl
    have hAll:(∀j,renewalChoosesOlder rVec (R v).1
        ((R v).2.1+(S j (R v)).toReal) (M j) (I j))↔
        (v∈extGood∧∀j,¬renewalActualOpenAt ((s₀ v.2+(S' j v).toReal)/r) v.1):=by
      simpa only [hTimes] using he
    have hClosed:(∀j,renewalActualOpenAt ((s₀ v.2+(S' j v).toReal)/r)
        v.1↔False)↔(∀j,¬renewalActualOpenAt ((s₀ v.2+(S' j v).toReal)/r) v.1):=by
      simp only [iff_false]
    -- Reduce just the four indicator gates. Keep actual trajectory
    -- and kernel evaluation opaque, to avoid costly dependent
    -- instance reductions while proving the elementary partition.
    simp only [G',G,F,renewalExperimentPrefixWeight,indicator_apply,mem_setOf_eq]
    change (if renewalElapsedFinite S' T' U' v∧
        (∀j,renewalActualOpenAt ((s₀ v.2+(S' j v).toReal)/r) v.1↔False)
        then (if v∈extGood then f (renewalExperimentParam (R v)) else 0) else 0)=
      (if renewalElapsedFinite S T U (R v) then
        (if ∀j,renewalChoosesOlder rVec (R v).1
          ((R v).2.1+(S j (R v)).toReal) (M j) (I j)
          then f (renewalExperimentParam (R v)) else 0) else 0)
    simp only [hFin,hClosed,hAll]
    by_cases hF:renewalElapsedFinite S T U (R v) <;>
      by_cases hExt:v∈extGood <;>
      by_cases hCl:∀j,¬renewalActualOpenAt ((s₀ v.2+(S' j v).toReal)/r) v.1 <;>
      simp only [hF,hExt,hCl,true_and,false_and,and_true,and_false,if_true,if_false] <;> simp
  have hAt:∀v,(R v).1 i=v.1:=fun v=>renewalInsertClock_same i v.2.1 v.1
  have hLeft:(∫⁻v,{v|¬renewalActualOpenAt ((v.2.1+(T v).toReal)/r) (v.1 i)∧
        renewalActualOpenAt ((v.2.1+(U v).toReal)/r) (v.1 i)}.indicator G v∂renewalExperimentLaw n)=
      ∫⁻v,{v|¬renewalActualOpenAt ((s₀ v.2+(T' v).toReal)/r) v.1∧
        renewalActualOpenAt ((s₀ v.2+(U' v).toReal)/r) v.1}.indicator G' v∂P:=by
    rw [renewalExperiment_section_integral i]
    apply lintegral_congr
    intro v
    change {q:RenewalExperiment n|¬renewalActualOpenAt ((q.2.1+(T q).toReal)/r) (q.1 i)∧
          renewalActualOpenAt ((q.2.1+(U q).toReal)/r) (q.1 i)}.indicator G (R v)=
      {q:RenewalPhase×RenewalOutside n|¬renewalActualOpenAt ((s₀ q.2+(T' q).toReal)/r) q.1∧
          renewalActualOpenAt ((s₀ q.2+(U' q).toReal)/r) q.1}.indicator G' v
    have hTime:(R v).2.1=s₀ v.2:=rfl
    have hT:T (R v)=T' v:=rfl
    have hU:U (R v)=U' v:=rfl
    simp only [indicator_apply,mem_setOf_eq,hAt,hTime,hT,hU,←hGG]
  have hRight:(∫⁻v,G v*renewalHazardWeight (((U v).toReal-(T v).toReal)/r)∂renewalExperimentLaw n)=
      ∫⁻v,G' v*renewalHazardWeight (((U' v).toReal-(T' v).toReal)/r)∂P:=by
    rw [renewalExperiment_section_integral i]
    apply lintegral_congr
    intro v
    rw [hGG]
    rfl
  rw [hLeft,hRight]
  exact hHaz

end Caloric.Actual
