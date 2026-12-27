import Caloric.ActualSelectionTailDelay

/-! Source-only selection first complete tail, active-tail localization,
and finite correction-chain mass. The incoming law is a genuine phase-adapted
joint time density/conditional position law at the old entrance; no selected
edge hazard is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

def selectionOpenInput {n B : ℕ} (a : ℝ≥0) (s : Fin (n+1))
    (f : RenewalIncomingParam n → ℝ≥0∞) : RenewalIncomingParam n → ℝ≥0∞ :=
  {v | selectionTailOpen B a s.val v.1 v.2}.indicator f

theorem selectionOpenInput_measurable {n B : ℕ} (a : ℝ≥0) (s : Fin (n+1))
    (f : RenewalIncomingParam n → ℝ≥0∞) (hf : Measurable f) :
    Measurable (selectionOpenInput (B:=B) a s f) := by
  unfold selectionOpenInput
  apply hf.indicator
  have he : {v : RenewalIncomingParam n | selectionTailOpen B a s.val v.1 v.2} =
      ⋃ k : Fin (n+1), {v | s.val ≤ k.val ∧
        renewalActualOpenAt (v.2 / renewalListScale B a k.val) (v.1 k)} := by
    ext v; simp [selectionTailOpen]
  rw [he]
  apply MeasurableSet.iUnion
  intro k
  have hG : Measurable (fun v : RenewalIncomingParam n =>
      (v.2 / renewalListScale B a k.val, v.1 k)) :=
    (measurable_snd.div_const _).prodMk ((measurable_pi_apply k).comp measurable_fst)
  exact (MeasurableSet.const _).inter (hG renewalActualOpenAt_joint_measurable)

theorem selectionOpenInput_adapted {n B : ℕ} (hB : 0 < B) {a : ℝ≥0} (ha : 0 < a)
    (s : Fin (n+1)) (f : RenewalIncomingParam n → ℝ≥0∞)
    (hf : renewalInputDensityAdapted (fun j => renewalListScale B a j.val)
      (fun j => renewalListScale_pos hB ha j.val) f) :
    renewalInputDensityAdapted (fun j => renewalListScale B a j.val)
      (fun j => renewalListScale_pos hB ha j.val) (selectionOpenInput (B:=B) a s f) := by
  intro t
  let r : Fin (n+1) → ℝ := fun j => renewalListScale B a j.val
  let hr : ∀j, 0 < r j := fun j => renewalListScale_pos hB ha j.val
  let m := renewalFamilyFiltration r hr t
  let A : Set (RenewalFamily (n+1)) := {w | selectionTailOpen B a s.val w t}
  have hH : Measurable[m] (renewalFamilyHistory r t) := measurable_iff_comap_le.mpr le_rfl
  have hA : MeasurableSet[m] A := by
    have he : A = ⋃ k : Fin (n+1), {w | s.val ≤ k.val ∧
        (0 < (renewalFamilyHistory r t w k).2 ∧ (renewalFamilyHistory r t w k).2 < 1)} := by
      ext w
      simp only [A, selectionTailOpen, mem_setOf_eq, mem_iUnion]
      constructor
      · rintro ⟨k,hk,ho⟩
        exact ⟨k,hk,(renewalActualOpenAt_age (t/r k) (w k)).mp ho⟩
      · rintro ⟨k,hk,ho⟩
        exact ⟨k,hk,(renewalActualOpenAt_age (t/r k) (w k)).mpr ho⟩
    rw [he]
    apply MeasurableSet.iUnion
    intro k
    have hAge : Measurable[m] (fun w => (renewalFamilyHistory r t w k).2) :=
      measurable_snd.comp ((measurable_pi_apply k).comp hH)
    exact (MeasurableSet.const _).inter ((measurableSet_lt
      (measurable_const : Measurable[m] (fun _ : RenewalFamily (n+1) => (0:ℝ))) hAge).inter
      (measurableSet_lt hAge (measurable_const : Measurable[m] (fun _ : RenewalFamily (n+1) => (1:ℝ)))))
  change Measurable[m] (A.indicator (fun w => f (w,t)))
  exact (hf t).indicator hA

theorem selectionOpenInput_zero {n B : ℕ} (a : ℝ≥0) (s : Fin (n+1))
    (f : RenewalIncomingParam n → ℝ≥0∞) (w : RenewalFamily (n+1)) (t : ℝ)
    (h : ¬selectionTailOpen B a s.val w t) :
    selectionOpenInput (B:=B) a s f (w,t) = 0 :=
  indicator_of_notMem h f

theorem selectionExperiment_zero_if_tail_closed {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ){C:Set (Spatial 1)}(hC:IsClosed C)
    {x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)(v:RenewalExperiment n)(s:Fin (n+1))
    (hClosed:¬selectionTailOpen B a s.val v.1 v.2.1)
    (hp:v.2.2.2 0=0):
    renewalExperimentElapsed B a κ C x₀ s.val v=0:=by
  let z:SpaceTime 1:=(renewalIncomingPoint κ C x₀ v,timeMake v.2.1)
  let Ω:=renewalTailDomain B a v.1 C s.val
  have hz:z∉Ω:=by
    apply (renewalTailDomain_notMem_iff hB ha v.1 C s.val z).mpr
    refine ⟨renewalIncomingPoint_mem κ hx₀ v,?_⟩
    intro i hi
    intro ho
    apply hClosed
    exact ⟨i,hi,by simpa [z,timeValue_make] using ho⟩
  exact renewal_exitTime_zero_of_outside (renewalTailDomain_open B a _ hC s.val) hz _ hp

theorem selectionCorrection_prefix_weight_open {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ){C:Set (Spatial 1)}(hC:IsClosed C)
    {x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (s:Fin (n+1))(f:RenewalIncomingParam n→ℝ≥0∞)
    (hOlder:∀w t i,i.val<s.val→ renewalActualOpenAt (t/renewalListScale B a i.val) (w i)→ f (w,t)=0)
    (i:Fin (n+1))(L:List (Fin (n+1))):
    let A:Set (RenewalExperiment n):={v|renewalActualChain (B:=B) a κ C x₀ v (s::i::L)}
    A.indicator (fun v=>f (renewalExperimentParam v))=ᵐ[renewalExperimentLaw n]
      A.indicator (fun v=>selectionOpenInput (B:=B) a s f (renewalExperimentParam v)):=by
  intro A
  have hZero:∀ᵐv∂renewalExperimentLaw n,v.2.2.2 0=0:=by
    have hPath:∀ᵐp∂wienerMeasure 1,p 0=0:=wiener_zero_ae (wienerLaw_actual 1)
    have hm:MeasurableSet {v:RenewalExperiment n|v.2.2.2 0=0}:=
      measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd.snd.snd) measurable_const
    change ∀ᵐv∂(renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod
      (renewalUnitUniform.prod (wienerMeasure 1))),v.2.2.2 0=0
    have hU:∀ᵐv∂renewalUnitUniform.prod (wienerMeasure 1),v.2 0=0:=by
      have hMeas:MeasurableSet {v:ℝ×SpatialPath 1|v.2 0=0}:=
        measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd) measurable_const
      exact (Measure.ae_prod_iff_ae_ae hMeas).mpr (ae_of_all _ (fun u=>hPath))
    have hT:∀ᵐv∂(volume:Measure ℝ).prod (renewalUnitUniform.prod (wienerMeasure 1)),v.2.2 0=0:=by
      have hMeas:MeasurableSet {v:RenewalInputExternal|v.2.2 0=0}:=
        measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd.snd) measurable_const
      exact (Measure.ae_prod_iff_ae_ae hMeas).mpr (ae_of_all _ (fun t=>hU))
    exact (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all _ (fun w=>hT))
  filter_upwards [hZero] with v hv
  by_cases hA:v∈A
  · rw [indicator_of_mem hA,indicator_of_mem hA]
    by_cases ho:selectionTailOpen B a s.val v.1 v.2.1
    · exact (indicator_of_mem (show renewalExperimentParam v∈
        {q:RenewalIncomingParam n|selectionTailOpen B a s.val q.1 q.2} from ho) f).symm
    · have hT:=selectionExperiment_zero_if_tail_closed hB ha κ hC hx₀ v s ho hv
      have hs:renewalActualStep (B:=B) a κ C x₀ v s i:=
        (List.isChain_cons_cons.mp hA).1
      have hi:i.val<s.val:=hs.1
      have hO:renewalActualOpenAt (v.2.1/renewalListScale B a i.val) (v.1 i):=by
        have h:=hs.2.1
        change renewalActualOpenAt ((v.2.1+(renewalExperimentElapsed B a κ C x₀ s.val v).toReal)/
          renewalListScale B a i.val) (v.1 i) at h
        simpa [hT] using h
      change f (v.1,v.2.1)=selectionOpenInput (B:=B) a s f (v.1,v.2.1)
      rw [selectionOpenInput_zero a s f _ _ ho]
      exact hOlder v.1 v.2.1 i hi hO
  · rw [indicator_of_notMem hA,indicator_of_notMem hA]

theorem selectionChainMass_open_eq {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ){C:Set (Spatial 1)}(hC:IsClosed C)
    {x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (s:Fin (n+1))(f:RenewalIncomingParam n→ℝ≥0∞)
    (hOlder:∀w t i,i.val<s.val→ renewalActualOpenAt (t/renewalListScale B a i.val) (w i)→ f (w,t)=0)
    (P:List (Fin (n+1)))(i:Fin (n+1)):
    renewalActualChainMass (B:=B) a κ C x₀ f (s::(P++[i]))=
      renewalActualChainMass (B:=B) a κ C x₀ (selectionOpenInput (B:=B) a s f)
        (s::(P++[i])):=by
  unfold renewalActualChainMass renewalActualChainWeight
  apply lintegral_congr_ae
  cases P with
  | nil=>exact selectionCorrection_prefix_weight_open hB ha κ hC hx₀ s f hOlder i []
  | cons m Q=>exact selectionCorrection_prefix_weight_open hB ha κ hC hx₀ s f hOlder m (Q++[i])

theorem selection_experiment_first_newly_open {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)
    (s i:Fin (n+1))(hi:i.val<s.val)(w₀:RenewalPhase)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) f):
    let U:=renewalExperimentElapsed B a κ C x₀ s.val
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
  have hUM:Measurable U':=(renewalExperimentElapsed_measurable hB ha κ hC x₀ s.val).comp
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

end Caloric.Actual
