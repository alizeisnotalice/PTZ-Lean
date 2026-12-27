import Caloric.ActualRenewalWienerPast

/-! Actual full future Wiener law at a finite genuine first exit
after restricting by any stopped-past event (not just an event
of stopped time/location). This is the missing causal pathwise
selection receiver for a prescribed strictly decreasing list prefix.
Grid Markov uses the actual past of every cell, bounded continuous
tests converge by the verified full-path grid theorem, then the true
finite-exit exhaustion gives exact product law. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Real Filter Metric MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000

theorem renewal_exitGrid_test_limit_finite {n : ℕ} {P : Measure (SpatialPath n)}
    [IsFiniteMeasure P] {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) {t : ℝ≥0} (ht : 0<t)
    {H : SpatialPath n×ℝ≥0→ℝ} (hH : Continuous H) {M : ℝ}
    (hM : ∀ w,‖H w‖≤M) :
    Tendsto (fun N=>∫ p in exitGridCovered c Ω z t N,
      H (p,exitGridApprox c Ω z t N p) ∂P) atTop
      (𝓝 (∫ p in {p | 0<exitTime c Ω z p ∧ exitTime c Ω z p<(t:ℝ≥0∞)},
        H (p,(exitTime c Ω z p).toNNReal) ∂P)) := by
  let A (N : ℕ) := exitGridCovered c Ω z t N
  let S : Set (SpatialPath n) := {p | 0<exitTime c Ω z p ∧ exitTime c Ω z p<(t:ℝ≥0∞)}
  let F (N : ℕ) (p : SpatialPath n) := H (p,exitGridApprox c Ω z t N p)
  let G (p : SpatialPath n) := H (p,(exitTime c Ω z p).toNNReal)
  have hS : MeasurableSet S := (measurableSet_lt measurable_const (exitTime_measurable hΩ z)).inter
    (measurableSet_lt (exitTime_measurable hΩ z) measurable_const)
  have hA (N : ℕ) : MeasurableSet (A N) := exitGridCovered_measurable (c:=c) hΩ z t N
  have hF (N : ℕ) : Measurable (F N) :=
    hH.measurable.comp (measurable_id.prodMk (exitGridApprox_measurable (c:=c) hΩ z t N))
  have hM0 : 0≤M := norm_nonneg (H (0,0)) |>.trans (hM _)
  change Tendsto (fun N=>∫ p in A N,F N p ∂P) atTop (𝓝 (∫ p in S,G p ∂P))
  have h1 : (fun N=>∫ p in A N,F N p ∂P)=(fun N=>∫ p,(A N).indicator (F N) p ∂P) :=
    funext fun N=>(integral_indicator (hA N)).symm
  rw [h1,←integral_indicator hS]
  apply tendsto_integral_of_dominated_convergence (fun _=>M)
  · exact fun N=>((hF N).indicator (hA N)).aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact ae_of_all _ fun p=>by
      by_cases hp:p∈A N
      · simpa [hp,F] using hM (p,exitGridApprox c Ω z t N p)
      · simp [hp,hM0]
  · exact ae_of_all _ fun p=>by
      by_cases hp:p∈S
      · have he := exitGridCovered_eventually ht p hp.1 hp.2
        have hT := exitGridApprox_tendsto ht p hp.1 hp.2
        have hconv : Tendsto (fun N=>F N p) atTop (𝓝 (G p)) :=
          hH.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hT)
        have hEq : (fun N=>(A N).indicator (F N) p)=ᶠ[atTop](fun N=>F N p) := by
          filter_upwards [he] with N hN
          exact indicator_of_mem hN _
        rw [indicator_of_mem hp]
        exact (tendsto_congr' hEq).mpr hconv
      · have h : ∀ N,p∉A N := fun N hN=>hp (exitGridCovered_subset_strict ht N hN)
        simp [h,hp,tendsto_const_nhds]

/-- Actual grid equality with arbitrary selected prior path event.
hPast means A∩{τ≤s} is a true event of the finite Wiener past at s. -/
theorem renewal_exitGrid_markov_selected {n:ℕ}{P:Measure (SpatialPath n)}
    (hP:WienerLaw P){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty)
    (z:SpaceTime n)(x:Spatial n){A:Set (SpatialPath n)}(hA:MeasurableSet A)
    (hPast:∀s:ℝ≥0,∃ E:Set (CoordinatePast n s),MeasurableSet E∧
      A∩{p|exitTime .forward Ω z p≤(s:ℝ≥0∞)}=coordPast s ⁻¹' E)
    {t:ℝ≥0}(ht:0<t)(φ:StopFrame n→ᵇℝ)(N:ℕ):
    (∫p in A∩exitGridCovered .forward Ω z t N,φ (actualFrame x p (exitGridApprox .forward Ω z t N p)) ∂P)=
     ∫p in A∩exitGridCovered .forward Ω z t N,fullFutureTest φ (actualState x p (exitGridApprox .forward Ω z t N p)) ∂P:=by
  letI:=hP.probability
  let τ:=exitGridApprox .forward Ω z t N
  let F (p:SpatialPath n):=φ (actualFrame x p (τ p))
  let G (p:SpatialPath n):=fullFutureTest φ (actualState x p (τ p))
  have hτ:=exitGridApprox_measurable (c:=Clock.forward) hΩ z t N
  have hF:Measurable F:=φ.continuous.measurable.comp
    ((actualFrame_joint_continuous x).measurable.comp (measurable_id.prodMk hτ))
  have hG:Measurable G:=(fullFutureTest_continuous φ).measurable.comp
    ((actualState_joint_continuous x).measurable.comp (measurable_id.prodMk hτ))
  have hFi:Integrable F P:=Integrable.of_bound hF.aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun _=>φ.norm_coe_le_norm _)
  have hGi:Integrable G P:=Integrable.of_bound hG.aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun _=>fullFutureTest_norm_le _ _)
  let I:=Finset.Icc 1 N
  let C (j:ℕ):=A∩exitGridCell .forward Ω z t N j
  have hCj:∀j,MeasurableSet (C j):=fun j=>hA.inter (exitGridCell_measurable hΩ z t N j)
  have hDis:(↑I:Set ℕ).Pairwise (Disjoint on C):=by
    intro i hi j hj hne
    exact (exitGridCell_disjoint z t N hne).mono inter_subset_right inter_subset_right
  have he:A∩exitGridCovered .forward Ω z t N=⋃ j∈I,C j:=by
    ext p
    rw [exitGridCovered_eq_union]
    constructor
    · rintro ⟨hp,hU⟩
      obtain ⟨j,hj,hc⟩:=mem_iUnion₂.mp hU
      exact mem_iUnion₂.mpr ⟨j,hj,hp,hc⟩
    · intro hp
      obtain ⟨j,hj,hc⟩:=mem_iUnion₂.mp hp
      exact ⟨hc.1,mem_iUnion₂.mpr ⟨j,hj,hc.2⟩⟩
  change (∫p in A∩exitGridCovered .forward Ω z t N,F p ∂P)=
    ∫p in A∩exitGridCovered .forward Ω z t N,G p ∂P
  rw [he,integral_biUnion_finset I (fun i _=>hCj i) hDis (fun _ _=>hFi.integrableOn),
    integral_biUnion_finset I (fun i _=>hCj i) hDis (fun _ _=>hGi.integrableOn)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':=Finset.mem_Icc.mp hj
  let s:=exitGridTime t N j
  obtain ⟨E,hE,hEP⟩:=hPast s
  obtain ⟨B,hB,hBP⟩:=exitGridCell_past (c:=Clock.forward) hΩ hC z t N j
  have hCpast:C j=coordPast s ⁻¹' (E∩B):=by
    have he:C j=(A∩{p|exitTime .forward Ω z p≤(s:ℝ≥0∞)})∩
        exitGridCell .forward Ω z t N j:=by
      ext p
      constructor
      · rintro ⟨hp,hc⟩
        exact ⟨⟨hp,hc.2⟩,hc⟩
      · rintro ⟨⟨hp,_⟩,hc⟩
        exact ⟨hp,hc⟩
    rw [he,hEP,hBP,←preimage_inter]
  have hl:(∫p in C j,F p∂P)=∫p in C j,φ (actualFrame x p s)∂P:=by
    apply setIntegral_congr_fun (hCj j)
    intro p hp
    unfold F τ
    rw [exitGridApprox_on_cell ht hj' hp.2]
  have hr:(∫p in C j,G p∂P)=∫p in C j,fullFutureTest φ (actualState x p s)∂P:=by
    apply setIntegral_congr_fun (hCj j)
    intro p hp
    unfold G τ
    rw [exitGridApprox_on_cell ht hj' hp.2]
  rw [hl,hr,hCpast]
  exact deterministic_full_markov hP x s φ (hE.inter hB)

/-- Strict finite horizon selected-past equality. Dominated
convergence uses the finite RESTRICTED law; the Wiener Markov
identity itself is applied only to the original Wiener measure. -/
theorem renewal_stopped_markov_selected_strict {n:ℕ}{P:Measure (SpatialPath n)}
    (hP:WienerLaw P){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty)
    {z:SpaceTime n}(hz:z∈Ω)(x:Spatial n){A:Set (SpatialPath n)}(hA:MeasurableSet A)
    (hPast:∀s:ℝ≥0,∃ E:Set (CoordinatePast n s),MeasurableSet E∧
      A∩{p|exitTime .forward Ω z p≤(s:ℝ≥0∞)}=coordPast s ⁻¹' E)
    {t:ℝ≥0}(ht:0<t)(φ:StopFrame n→ᵇℝ):
    (∫p in A∩exitBefore .forward Ω z t,φ (actualFrame x p (exitTime .forward Ω z p).toNNReal) ∂P)=
      ∫p in A∩exitBefore .forward Ω z t,fullFutureTest φ (actualState x p (exitTime .forward Ω z p).toNNReal) ∂P:=by
  letI:=hP.probability
  let Q:=P.restrict A
  let S:Set (SpatialPath n):={p|0<exitTime .forward Ω z p∧exitTime .forward Ω z p<(t:ℝ≥0∞)}
  let E:=exitBefore .forward Ω z t
  let F (w:SpatialPath n×ℝ≥0):=φ (actualFrame x w.1 w.2)
  let G (w:SpatialPath n×ℝ≥0):=fullFutureTest φ (actualState x w.1 w.2)
  have hF:Continuous F:=φ.continuous.comp (actualFrame_joint_continuous x)
  have hG:Continuous G:=(fullFutureTest_continuous φ).comp (actualState_joint_continuous x)
  have hL:=renewal_exitGrid_test_limit_finite (P:=Q) (c:=Clock.forward) hΩ z ht hF
    (fun w=>φ.norm_coe_le_norm _)
  have hR:=renewal_exitGrid_test_limit_finite (P:=Q) (c:=Clock.forward) hΩ z ht hG
    (M:=‖φ‖) (fun w=>fullFutureTest_norm_le _ _)
  have heq:(fun N=>∫p in exitGridCovered .forward Ω z t N,F (p,exitGridApprox .forward Ω z t N p) ∂Q)=
    (fun N=>∫p in exitGridCovered .forward Ω z t N,G (p,exitGridApprox .forward Ω z t N p) ∂Q):=by
    funext N
    change (∫p,F (p,exitGridApprox .forward Ω z t N p)
      ∂(P.restrict A).restrict (exitGridCovered .forward Ω z t N))=
      ∫p,G (p,exitGridApprox .forward Ω z t N p)
      ∂(P.restrict A).restrict (exitGridCovered .forward Ω z t N)
    rw [Measure.restrict_restrict (exitGridCovered_measurable hΩ z t N),inter_comm]
    exact renewal_exitGrid_markov_selected hP hΩ hC z x hA hPast ht φ N
  rw [heq] at hL
  have hh:=tendsto_nhds_unique hL hR
  have hE:MeasurableSet E:=exitBefore_measurable hΩ z t
  have hS:MeasurableSet S:=(measurableSet_lt measurable_const (exitTime_measurable hΩ z)).inter
    (measurableSet_lt (exitTime_measurable hΩ z) measurable_const)
  have hmem:∀ᵐp∂P,p∈S↔p∈E:=by
    filter_upwards [wiener_zero_ae hP] with p hp
    have hp0:=exitTime_pos_of_start_inside (c:=Clock.forward) hΩ hz hp
    simp [S,E,exitBefore,hp0]
  have hmemQ:∀ᵐp∂Q,p∈S↔p∈E:=ae_restrict_of_ae hmem
  have hEq (H:SpatialPath n→ℝ): E.indicator H=ᵐ[Q] S.indicator H:=by
    filter_upwards [hmemQ] with p hp
    by_cases h:p∈S
    · rw [indicator_of_mem (hp.mp h),indicator_of_mem h]
    · have h':p∉E:=fun hp'=>h (hp.mpr hp')
      rw [indicator_of_notMem h',indicator_of_notMem h]
  change (∫p,F (p,(exitTime .forward Ω z p).toNNReal) ∂P.restrict (A∩E))=
    ∫p,G (p,(exitTime .forward Ω z p).toNNReal) ∂P.restrict (A∩E)
  rw [inter_comm A E,←Measure.restrict_restrict hE]
  change (∫p in E,F (p,(exitTime .forward Ω z p).toNNReal) ∂Q)=
    ∫p in E,G (p,(exitTime .forward Ω z p).toNNReal) ∂Q
  rw [←integral_indicator hE,←integral_indicator hE,
    integral_congr_ae (hEq _),integral_congr_ae (hEq _),
    integral_indicator hS,integral_indicator hS]
  exact hh

/-- Exact whole-continuous-future law under any actual finite selected
prefix from the original Wiener path. This is sufficient to multiply
true conditional delay bounds along reached decreasing-list events.
The original start is inside the current domain; in Lemma9 this holds
on the only relevant incoming carrier (newest open). -/
theorem renewal_stopped_frame_past_event {n:ℕ}{P:Measure (SpatialPath n)}
    (hP:WienerLaw P){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty)
    {z:SpaceTime n}(hz:z∈Ω)(x:Spatial n){A:Set (SpatialPath n)}(hA:MeasurableSet A)
    (hPast:∀s:ℝ≥0,∃ E:Set (CoordinatePast n s),MeasurableSet E∧
      A∩{p|exitTime .forward Ω z p≤(s:ℝ≥0∞)}=coordPast s ⁻¹' E):
    let R:=P.restrict (A∩finiteExitSet .forward Ω z)
    let τ (p:SpatialPath n):=(exitTime .forward Ω z p).toNNReal
    Measure.map (fun p=>actualFrame x p (τ p)) R=
      (Measure.map (fun p=>actualState x p (τ p)) R).prod (wienerMeasure n):=by
  letI:=hP.probability
  dsimp only
  let R:=P.restrict (A∩finiteExitSet .forward Ω z)
  let Q:=P.restrict A
  let τ (p:SpatialPath n):=(exitTime .forward Ω z p).toNNReal
  let F (p:SpatialPath n):=actualFrame x p (τ p)
  let V (p:SpatialPath n):=actualState x p (τ p)
  have hτ:Measurable τ:=exitNNReal_measurable hΩ z
  have hF:Measurable F:=(actualFrame_joint_continuous x).measurable.comp (measurable_id.prodMk hτ)
  have hV:Measurable V:=(actualState_joint_continuous x).measurable.comp (measurable_id.prodMk hτ)
  have hS:MeasurableSet (finiteExitSet .forward Ω z):=finiteExitSet_measurable hΩ z
  have hR:R=Q.restrict (finiteExitSet .forward Ω z):=by
    unfold R Q
    rw [Measure.restrict_restrict hS,inter_comm]
  change Measure.map F R=(Measure.map V R).prod (wienerMeasure n)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_map hF.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  have hInt:Integrable (fun w:StopFrame n=>φ w) ((Measure.map V R).prod (wienerMeasure n)):=
    Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun w=>φ.norm_coe_le_norm w)
  rw [integral_prod _ hInt]
  change (∫p,φ (F p)∂R)=∫w,fullFutureTest φ w∂Measure.map V R
  rw [integral_map hV.aemeasurable (fullFutureTest_continuous φ).measurable.aestronglyMeasurable]
  let L (p:SpatialPath n):=φ (F p)
  let G (p:SpatialPath n):=fullFutureTest φ (V p)
  have hLm:Measurable L:=φ.continuous.measurable.comp hF
  have hGm:Measurable G:=(fullFutureTest_continuous φ).measurable.comp hV
  have hL:=finiteExit_test_limit (P:=Q) (c:=Clock.forward) hΩ z hLm (norm_nonneg φ)
    (fun p=>φ.norm_coe_le_norm _)
  have hG:=finiteExit_test_limit (P:=Q) (c:=Clock.forward) hΩ z hGm (norm_nonneg φ)
    (fun p=>fullFutureTest_norm_le _ _)
  have he:(fun j:ℕ=>∫p in exitBefore .forward Ω z (j+1:ℝ≥0),L p ∂Q)=
      (fun j:ℕ=>∫p in exitBefore .forward Ω z (j+1:ℝ≥0),G p ∂Q):=by
    funext j
    let E:=exitBefore .forward Ω z (j+1:ℝ≥0)
    have hE:MeasurableSet E:=exitBefore_measurable hΩ z _
    change (∫p,L p∂(P.restrict A).restrict E)=∫p,G p∂(P.restrict A).restrict E
    rw [Measure.restrict_restrict hE,inter_comm]
    exact renewal_stopped_markov_selected_strict hP hΩ hC hz x hA hPast (by positivity) φ
  rw [he] at hL
  rw [hR]
  exact tendsto_nhds_unique hL hG

end Caloric.Actual
