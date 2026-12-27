import Caloric.ActualSteadyReleaseOccupancy

/-! Genuine summed release visits of the actual point process driven
by steady unit input at one fixed representative. Every finite
cumulative restart series has time-window cap two, hence so does
the entire increasing series. No density of a model is substituted. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Function
set_option maxHeartbeats 800000

def steadyOpenInput (w:RenewalPhase)(x:Spatial 1):Measure RenewalReleaseState:=
    Measure.map (fun t:ℝ=>(t,x)) (volume.restrict {t|renewalActualOpenAt t w})

lemma steadyOpenInput_support {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase){x:Spatial 1}(hx:x∈C):
    ∀ᵐs∂steadyOpenInput w x,s∈renewalReleaseLive C w:=by
  let F(t:ℝ):RenewalReleaseState:=(t,x)
  have hF:Measurable F:=measurable_id.prodMk measurable_const
  change ∀ᵐs∂Measure.map F (volume.restrict {t|renewalActualOpenAt t w}),s∈renewalReleaseLive C w
  change ∀ᵐs∂Measure.map F (volume.restrict {t|renewalActualOpenAt t w}),s.2∈C∧renewalActualOpenAt s.1 w
  rw [ae_map_iff hF.aemeasurable (renewalReleaseLive_measurable hC w)]
  have hM:MeasurableSet {t|renewalActualOpenAt t w}:=(measurable_id.prodMk measurable_const) renewalActualOpenAt_joint_measurable
  exact (ae_restrict_mem hM).mono (fun t ht=>⟨hx,ht⟩)

lemma steadyOpenInput_time_cap (w:RenewalPhase)(x:Spatial 1):windowTimeCap w 1 (steadyOpenInput w x):=by
  intro j
  let F(t:ℝ):RenewalReleaseState:=(t,x)
  have hF:Measurable F:=measurable_id.prodMk measurable_const
  change (Measure.map Prod.fst (Measure.map F (volume.restrict {t|renewalActualOpenAt t w}))).restrict
    (actualRenewalWindow w j)≤_
  rw [Measure.map_map measurable_fst hF]
  change (Measure.map id (volume.restrict {t|renewalActualOpenAt t w})).restrict (actualRenewalWindow w j)≤_
  rw [Measure.map_id,Measure.restrict_restrict (actualRenewalWindow_measurable w j),one_smul]
  exact Measure.restrict_mono inter_subset_left le_rfl

lemma actual_windowTimeCap_add (w:RenewalPhase){a b:ℝ≥0∞}{μ ν:Measure RenewalReleaseState}
    (hμ:windowTimeCap w a μ)(hν:windowTimeCap w b ν):windowTimeCap w (a+b) (μ+ν):=by
  intro j
  rw [Measure.map_add _ _ measurable_fst,Measure.restrict_add,add_smul]
  exact add_le_add (hμ j) (hν j)

lemma actual_windowTimeCap_mono (w:RenewalPhase){a b:ℝ≥0∞}{μ:Measure RenewalReleaseState}
    (hμ:windowTimeCap w a μ)(hab:a≤b):windowTimeCap w b μ:=by
  intro j
  apply (hμ j).trans
  apply Measure.le_iff.mpr
  intro S hS
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_left hab _

def steadyReleasePrefix (K:RenewalReleaseState→Measure RenewalReleaseState)(μ:Measure RenewalReleaseState):ℕ→Measure RenewalReleaseState:=
  Nat.rec μ (fun _ ν=>μ+ν.bind K)

lemma actual_steadyReleasePrefix_eq_sum (K:RenewalReleaseState→Measure RenewalReleaseState)(hK:Measurable K)
    (μ:Measure RenewalReleaseState)(n:ℕ):steadyReleasePrefix K μ n=∑k∈Finset.range (n+1),iterateSubkernel K μ k:=by
  have he (S:Finset ℕ): (∑k∈S,iterateSubkernel K μ k).bind K=
      ∑k∈S,iterateSubkernel K μ (k+1):=by
    classical
    induction S using Finset.induction_on with
    | empty=>simp [Measure.bind_zero_left]
    | insert k S hk ih=>
      rw [Finset.sum_insert hk,Finset.sum_insert hk,iterateSubkernel_succ K μ k,←ih]
      ext B hB
      rw [Measure.bind_apply hB hK.aemeasurable,Measure.add_apply,
        Measure.bind_apply hB hK.aemeasurable,Measure.bind_apply hB hK.aemeasurable,lintegral_add_measure]
  induction n with
  | zero=>simp [steadyReleasePrefix,iterateSubkernel_zero]
  | succ n ih=>
    change μ+(steadyReleasePrefix K μ n).bind K=_
    rw [ih,he]
    symm
    rw [Finset.sum_range_succ',iterateSubkernel_zero]
    ac_rfl

/-- The physical cap at each finite prefix. Statewise retention
and earlier-window densities are all genuine preceding proofs. -/
theorem actual_steady_release_prefix_cap {C:Set (Spatial 1)}(hC:IsCompact C)(w:RenewalPhase)
    {x:Spatial 1}(hx:x∈C)(n:ℕ):
    windowTimeCap w 2 (steadyReleasePrefix (renewalCompactReleaseKernel C hC.isClosed w) (steadyOpenInput w x) n)∧
    (∀ᵐs∂steadyReleasePrefix (renewalCompactReleaseKernel C hC.isClosed w) (steadyOpenInput w x) n,
      s∈renewalReleaseLive C w):=by
  let K:=renewalCompactReleaseKernel C hC.isClosed w
  let μ:=steadyOpenInput w x
  induction n with
  | zero=>
    exact ⟨actual_windowTimeCap_mono w (steadyOpenInput_time_cap w x) (by norm_num),steadyOpenInput_support hC.isClosed w hx⟩
  | succ n ih=>
    change windowTimeCap w 2 (μ+(steadyReleasePrefix K μ n).bind K)∧
      (∀ᵐs∂μ+(steadyReleasePrefix K μ n).bind K,s∈renewalReleaseLive C w)
    have hNext:=actual_release_occupancy_step hC w (steadyReleasePrefix K μ n) ih.1 ih.2
    have hOne:(2:ℝ≥0∞)*(1/2)=1:=by rw [one_div,ENNReal.mul_inv_cancel] <;> norm_num
    rw [hOne] at hNext
    refine ⟨?_,?_⟩
    · simpa only [one_add_one_eq_two] using actual_windowTimeCap_add w (steadyOpenInput_time_cap w x) hNext
    · exact ae_add_measure_iff.mpr ⟨steadyOpenInput_support hC.isClosed w hx,actual_release_state_support_bind hC.isClosed w _⟩

def actualSteadyReleaseOccupancy (C:Set (Spatial 1))(hC:IsClosed C)(w:RenewalPhase)(x:Spatial 1):Measure RenewalReleaseState:=
  Measure.sum (fun n:ℕ=>iterateSubkernel (renewalCompactReleaseKernel C hC w) (steadyOpenInput w x) n)

/-- True entire actual release-visit counting measure, with all
physical representative labels summed, has the literal uniform
window time-density cap two. -/
theorem actual_steady_release_occupancy_cap {C:Set (Spatial 1)}(hC:IsCompact C)(w:RenewalPhase)
    {x:Spatial 1}(hx:x∈C):windowTimeCap w 2 (actualSteadyReleaseOccupancy C hC.isClosed w x):=by
  intro j
  apply Measure.le_iff.mpr
  intro B hB
  let K:=renewalCompactReleaseKernel C hC.isClosed w
  let μ:=steadyOpenInput w x
  let E:=B∩actualRenewalWindow w j
  have hE:MeasurableSet E:=hB.inter (actualRenewalWindow_measurable w j)
  have hM:MeasurableSet (Prod.fst ⁻¹' E:Set RenewalReleaseState):=measurable_fst hE
  change (Measure.map Prod.fst (Measure.sum (fun n:ℕ=>iterateSubkernel K μ n))).restrict (actualRenewalWindow w j) B≤_
  rw [Measure.restrict_apply hB,Measure.map_apply measurable_fst hE,Measure.sum_apply _ hM,ENNReal.tsum_eq_iSup_nat]
  apply iSup_le;intro n
  cases n with
  | zero=>simp
  | succ n=>
    have hCap:((Measure.map Prod.fst (steadyReleasePrefix K μ n)).restrict (actualRenewalWindow w j)) B≤
        ((2:ℝ≥0∞)•volume.restrict (actualRenewalWindow w j)) B:=actual_steady_release_prefix_cap hC w hx n |>.1 j B
    rw [actual_steadyReleasePrefix_eq_sum K (Kernel.measurable K) μ n,Measure.restrict_apply hB,Measure.map_apply measurable_fst hE] at hCap
    have he(S:Finset ℕ):(∑k∈S,iterateSubkernel K μ k) (Prod.fst ⁻¹' E)=∑k∈S,iterateSubkernel K μ k (Prod.fst ⁻¹' E):=by
      classical
      induction S using Finset.induction_on with
      | empty=>simp
      | insert k S hk ih=>rw [Finset.sum_insert hk,Finset.sum_insert hk,Measure.add_apply,ih]
    exact (he _).symm ▸ hCap

end Caloric.Actual
