import Caloric.ActualFullFutureTests
import Caloric.ActualStoppedMarkov
import Caloric.ActualSurvivingHeat
import Mathlib.Topology.Metrizable.ContinuousMap

/-! Draft exact strong Markov law of the complete continuous future
at a true first exit, with actual stopped state/time. This removes
the need to postulate fresh Brownian continuation for trial kernels. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory Function

theorem actual_exitGrid_full_markov {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) (z : SpaceTime n) (x : Spatial n)
    {t : ℝ≥0} (ht : 0<t) (φ : StopFrame n→ᵇℝ) (N : ℕ) :
    (∫ p in exitGridCovered c Ω z t N,φ (actualFrame x p (exitGridApprox c Ω z t N p)) ∂P)=
      ∫ p in exitGridCovered c Ω z t N,fullFutureTest φ (actualState x p (exitGridApprox c Ω z t N p)) ∂P := by
  letI := hP.probability
  let τ := exitGridApprox c Ω z t N
  let F (p : SpatialPath n) := φ (actualFrame x p (τ p))
  let G (p : SpatialPath n) := fullFutureTest φ (actualState x p (τ p))
  have hτ := exitGridApprox_measurable (c:=c) hΩ z t N
  have hF : Measurable F := φ.continuous.measurable.comp
    ((actualFrame_joint_continuous x).measurable.comp (measurable_id.prodMk hτ))
  have hG : Measurable G := (fullFutureTest_continuous φ).measurable.comp
    ((actualState_joint_continuous x).measurable.comp (measurable_id.prodMk hτ))
  have hFi : Integrable F P := Integrable.of_bound hF.aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun _=>φ.norm_coe_le_norm _)
  have hGi : Integrable G P := Integrable.of_bound hG.aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun _=>fullFutureTest_norm_le _ _)
  let A := Finset.Icc 1 N
  have hA : (↑A : Set ℕ).Pairwise (Disjoint on (exitGridCell c Ω z t N)) :=
    fun i hi j hj hne=>exitGridCell_disjoint z t N hne
  change (∫ p in exitGridCovered c Ω z t N,F p ∂P)=∫ p in exitGridCovered c Ω z t N,G p ∂P
  rw [exitGridCovered_eq_union]
  rw [integral_biUnion_finset A (fun i _=>exitGridCell_measurable hΩ z t N i) hA (fun _ _=>hFi.integrableOn),
    integral_biUnion_finset A (fun i _=>exitGridCell_measurable hΩ z t N i) hA (fun _ _=>hGi.integrableOn)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  let s := exitGridTime t N j
  obtain ⟨B,hB,he⟩ := exitGridCell_past (c:=c) hΩ hC z t N j
  have hl : (∫ p in exitGridCell c Ω z t N j,F p ∂P)=
      ∫ p in exitGridCell c Ω z t N j,φ (actualFrame x p s) ∂P := by
    apply setIntegral_congr_fun (exitGridCell_measurable hΩ z t N j)
    intro p hp
    unfold F τ
    rw [exitGridApprox_on_cell ht hj' hp]
  have hr : (∫ p in exitGridCell c Ω z t N j,G p ∂P)=
      ∫ p in exitGridCell c Ω z t N j,fullFutureTest φ (actualState x p s) ∂P := by
    apply setIntegral_congr_fun (exitGridCell_measurable hΩ z t N j)
    intro p hp
    unfold G τ
    rw [exitGridApprox_on_cell ht hj' hp]
  rw [hl,hr,he]
  exact deterministic_full_markov hP x s φ hB

/-- Common dominated convergence for bounded continuous tests of an
actual path and its true exit time, using the already-proved exit
grid, without a hidden assumption about convergence of the path
after stopping. -/
theorem exitGrid_test_limit {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) {t : ℝ≥0} (ht : 0<t)
    {H : SpatialPath n×ℝ≥0→ℝ} (hH : Continuous H) {M : ℝ}
    (hM : ∀ w,‖H w‖≤M) :
    Tendsto (fun N=>∫ p in exitGridCovered c Ω z t N,
      H (p,exitGridApprox c Ω z t N p) ∂P) atTop
      (𝓝 (∫ p in {p | 0<exitTime c Ω z p ∧ exitTime c Ω z p<(t:ℝ≥0∞)},
        H (p,(exitTime c Ω z p).toNNReal) ∂P)) := by
  letI := hP.probability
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

theorem actual_stopped_full_markov_strict {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    (x : Spatial n) {t : ℝ≥0} (ht : 0<t) (φ : StopFrame n→ᵇℝ) :
    (∫ p in exitBefore c Ω z t,φ (actualFrame x p (exitTime c Ω z p).toNNReal) ∂P)=
      ∫ p in exitBefore c Ω z t,fullFutureTest φ (actualState x p (exitTime c Ω z p).toNNReal) ∂P := by
  letI := hP.probability
  let S : Set (SpatialPath n) := {p | 0<exitTime c Ω z p ∧ exitTime c Ω z p<(t:ℝ≥0∞)}
  let E := exitBefore c Ω z t
  let F (w : SpatialPath n×ℝ≥0) := φ (actualFrame x w.1 w.2)
  let G (w : SpatialPath n×ℝ≥0) := fullFutureTest φ (actualState x w.1 w.2)
  have hF : Continuous F := φ.continuous.comp (actualFrame_joint_continuous x)
  have hG : Continuous G := (fullFutureTest_continuous φ).comp (actualState_joint_continuous x)
  have hL := exitGrid_test_limit hP (c:=c) hΩ z ht hF (fun w=>φ.norm_coe_le_norm _)
  have hR := exitGrid_test_limit hP (c:=c) hΩ z ht hG (M:=‖φ‖) (fun w=>fullFutureTest_norm_le _ _)
  have heq : (fun N=>∫ p in exitGridCovered c Ω z t N,F (p,exitGridApprox c Ω z t N p) ∂P)=
      (fun N=>∫ p in exitGridCovered c Ω z t N,G (p,exitGridApprox c Ω z t N p) ∂P) := by
    funext N
    exact actual_exitGrid_full_markov hP hΩ hC z x ht φ N
  rw [heq] at hL
  have hh := tendsto_nhds_unique hL hR
  have hE : MeasurableSet E := exitBefore_measurable hΩ z t
  have hS : MeasurableSet S := (measurableSet_lt measurable_const (exitTime_measurable hΩ z)).inter
    (measurableSet_lt (exitTime_measurable hΩ z) measurable_const)
  have hmem : ∀ᵐ p ∂P,p∈S↔p∈E := by
    filter_upwards [wiener_zero_ae hP] with p hp
    have hp0 := exitTime_pos_of_start_inside (c:=c) hΩ hz hp
    simp [S,E,exitBefore,hp0]
  have hEq (H : SpatialPath n→ℝ) : E.indicator H=ᵐ[P] S.indicator H := by
    filter_upwards [hmem] with p hp
    by_cases h:p∈S
    · rw [indicator_of_mem (hp.mp h),indicator_of_mem h]
    · have h' : p∉E := fun hp'=>h (hp.mpr hp')
      rw [indicator_of_notMem h',indicator_of_notMem h]
  rw [←integral_indicator hE,←integral_indicator hE]
  change (∫ p,E.indicator (fun p=>F (p,(exitTime c Ω z p).toNNReal)) p ∂P)=
      ∫ p,E.indicator (fun p=>G (p,(exitTime c Ω z p).toNNReal)) p ∂P
  rw [integral_congr_ae (hEq _),integral_congr_ae (hEq _),integral_indicator hS,integral_indicator hS]
  exact hh

/-- Actual stopped state/future joint law equals the product of the
stopped state law and the canonical continuous Wiener measure. -/
theorem actual_stopped_full_frame_law {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    (x : Spatial n) {t : ℝ≥0} (ht : 0<t) :
    let R := P.restrict (exitBefore c Ω z t)
    let τ (p : SpatialPath n) := (exitTime c Ω z p).toNNReal
    Measure.map (fun p=>actualFrame x p (τ p)) R=
      (Measure.map (fun p=>actualState x p (τ p)) R).prod (wienerMeasure n) := by
  letI := hP.probability
  dsimp only
  let R := P.restrict (exitBefore c Ω z t)
  let τ (p : SpatialPath n) := (exitTime c Ω z p).toNNReal
  let F (p : SpatialPath n) := actualFrame x p (τ p)
  let V (p : SpatialPath n) := actualState x p (τ p)
  have hτ : Measurable τ := exitNNReal_measurable hΩ z
  have hF : Measurable F := (actualFrame_joint_continuous x).measurable.comp (measurable_id.prodMk hτ)
  have hV : Measurable V := (actualState_joint_continuous x).measurable.comp (measurable_id.prodMk hτ)
  change Measure.map F R=(Measure.map V R).prod (wienerMeasure n)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_map hF.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  have hInt : Integrable (fun w : StopFrame n=>φ w)
      ((Measure.map V R).prod (wienerMeasure n)) :=
    Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun w=>φ.norm_coe_le_norm w)
  rw [integral_prod _ hInt]
  change (∫ p,φ (F p) ∂R)=∫ w,fullFutureTest φ w ∂Measure.map V R
  rw [integral_map hV.aemeasurable (fullFutureTest_continuous φ).measurable.aestronglyMeasurable]
  exact actual_stopped_full_markov_strict hP hΩ hC hz x ht φ

end Caloric.Actual
