import Caloric.ActualSelectionDelayProbability

/-! True global probability of the post-stop Brownian spatial maximum,
then actual summable distance bound at common before-seven contacts.
All finite-stage stopping times and the future path are measured in
the original single-path product experiment. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric Function
set_option maxHeartbeats 1200000

def selectionDisplacementEvent (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(j:ℕ)(H:ℝ≥0)(r:ℝ):
    Set RenewalListSample:=
  {v|renewalListRunTime B a C j v≠⊤}∩
    {v|spatialPathShift (renewalListRunTime B a C j v).toNNReal v.2.2∈selectionDisplacementBad H r}

lemma selectionDisplacementEvent_measurable {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(j:ℕ)(H:ℝ≥0)(r:ℝ):
    MeasurableSet (selectionDisplacementEvent B a C j H r):=by
  let τ:=renewalListRunTime B a C j
  have hτ:Measurable τ:=renewalListRunTime_joint_measurable hB ha hC j
  have hS:Measurable (fun v:RenewalListSample=>spatialPathShift (τ v).toNNReal v.2.2):=
    (spatialPathShift_joint_continuous 1).measurable.comp
      ((ENNReal.measurable_toNNReal.comp hτ).prodMk measurable_snd.snd)
  exact ((measurableSet_eq_fun hτ measurable_const).compl).inter (hS (selectionDisplacementBad_measurable H r))

theorem actual_selection_global_displacement {M:ℕ}(hM:19≤M)(η:Measure (SpaceTime 1))
    [IsProbabilityMeasure η](j:ℕ){H:ℝ≥0}(hH:0<H){r:ℝ}(hr:0<r):
    selectionFullLaw η (selectionDisplacementEvent (2*sourceListK M) 1
      (renewalPhysicalCantor (contractRho M)) (j+1) H r)≤ENNReal.ofReal (8*(H:ℝ)/r^2):=by
  let B:=2*sourceListK M
  let C:=renewalPhysicalCantor (contractRho M)
  let E:=selectionDisplacementEvent B 1 C (j+1) H r
  have hK:=sourceListK_ge16 hM
  have hB:0<B:=by omega
  have hρ:0<contractRho M:=(sourceListRho_bounds hM).1
  have hρ1:contractRho M<1:=by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith
  have hC:IsCompact C:=renewalPhysicalCantor_compact hρ.le hρ1
  have hCn:C.Nonempty:=renewalPhysicalCantor_nonempty _
  have hE:MeasurableSet E:=selectionDisplacementEvent_measurable hB (by norm_num) hC.isClosed _ _ _
  unfold selectionFullLaw
  rw [Measure.prod_apply hE]
  have hSection(w:IndependentRenewalClocks):
      (η.prod (wienerMeasure 1)) (Prod.mk w⁻¹'E)≤ENNReal.ofReal (8*(H:ℝ)/r^2):=by
    let Ω:=renewalListDomain B 1 w C (j+1)
    have hΩ:IsOpen Ω:=renewalListDomain_open B 1 w hC.isClosed _
    have hN:Ωᶜ.Nonempty:=by
      unfold Ω renewalListDomain
      rw [compl_compl]
      exact actual_list_target_nonempty hK (by norm_num) _ (fun k _=>renewalPhysicalOnsets_sep hB (by norm_num) w k) hC hCn
    have hJ:MeasurableSet (Prod.mk w⁻¹'E):=(measurable_const.prodMk measurable_id) hE
    rw [Measure.prod_apply hJ]
    calc
      _≤∫⁻z,ENNReal.ofReal (8*(H:ℝ)/r^2)∂η:=lintegral_mono (fun z=>
        actual_selection_stopped_displacement_bound hΩ hN z hH hr)
      _=_:=by simp
  apply (lintegral_mono hSection).trans_eq
  simp

lemma selectionDisplacement_numeric {ρ:ℝ}(hρ:0<ρ)(j:ℕ):
    8*(selectionDelayH ρ j)^2/(selectionRadius ρ j/8)^2=
       2*((j+1:ℕ):ℝ)^(-8:ℝ):=by
  have hj:0<((j+1:ℕ):ℝ):=by positivity
  unfold selectionDelayH selectionRadius
  rw [show (-8:ℝ)= -(8:ℝ) by ring,rpow_neg hj.le]
  norm_num [Real.rpow_ofNat]
  field_simp [hρ.ne',hj.ne'] <;> ring

def selectionCloseFailure (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(j:ℕ)(R:ℝ):Set RenewalListSample:=
  {v|v∈selectionLimitBeforeSeven B a C ∧
    R/8<dist (selectionLimitRecord B a C v) (selectionStageRecord B a C j v)}

lemma selectionCloseFailure_measurable {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(j:ℕ)(R:ℝ):
    MeasurableSet (selectionCloseFailure B a C j R):=
  (selectionLimitBeforeSeven_measurable hB ha hC).inter
    (measurableSet_lt measurable_const ((selectionLimitRecord_measurable hB ha hC).dist
      (selectionStageRecord_measurable hB ha hC j)))

theorem actual_selection_close_failure_bound {M:ℕ}(hRow:M=43∨M=66)
    (η:Measure (SpaceTime 1))[IsProbabilityMeasure η](w₀:RenewalPhase)(j:ℕ)
    (hAC:∀ᵐg∂renewalEnvironment (j+1),
      (literalSourceStageKernel M (by omega:19≤M) η (j+1) g).fst≪(volume:Measure ℝ)):
    let ρ:=contractRho M
    let B:=2*sourceListK M
    let C:=renewalPhysicalCantor ρ
    selectionFullLaw η (selectionCloseFailure B 1 C (j+1) (selectionRadius ρ j))≤
      ENNReal.ofReal (4096*√ρ*((j+1:ℕ):ℝ)^(-6:ℝ))+
      ENNReal.ofReal (2*((j+1:ℕ):ℝ)^(-8:ℝ)):=by
  dsimp
  let ρ:=contractRho M
  let B:=2*sourceListK M
  let C:=renewalPhysicalCantor ρ
  let H:=selectionDelayH ρ j
  let R:=selectionRadius ρ j
  let T:ℝ≥0:=⟨H^2,sq_nonneg H⟩
  let E:Set RenewalListSample:={v|H^2<selectionElapsed B 1 C (j+1) v}
  let F:=selectionDisplacementEvent B 1 C (j+1) T (R/8)
  have hM:19≤M:=by omega
  have hρ:0<ρ:=(sourceListRho_bounds hM).1
  have hρ1:ρ<1:=by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith
  have hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  have hH:=selectionDelayH_pos hρ j
  have hR:=selectionRadius_pos hρ j
  have hIn:selectionCloseFailure B 1 C (j+1) R⊆E∪F:=by
    intro v hv
    have hf:=hv.1.1
    have hStage:=selectionStageBeforeSeven_of_limit hC (j+1) hv.1
    by_cases he:v∈E
    · exact Or.inl he
    · right
      refine ⟨hStage.1,?_⟩
      by_contra! h
      exact (not_lt_of_ge (actual_selection_close_path hC (j+1) v hf hH
        (selectionDelayH_vs_R hρ j) (le_of_not_gt he) h)) hv.2
  apply ((measure_mono hIn).trans (measure_union_le E F)).trans
  apply add_le_add
  · exact actual_selection_delay_probability hRow η w₀ j hAC
  · have hT:0<T:=by exact_mod_cast sq_pos_of_pos hH
    have h:=actual_selection_global_displacement hM η j hT (show 0<R/8 by positivity)
    rw [show (T:ℝ)=H^2 from rfl,selectionDisplacement_numeric hρ j] at h
    exact h

end Caloric.Actual
