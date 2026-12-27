import Caloric.ActualExitGrid

/-! Strong Markov receiver for the *actual first exit* at every
strictly earlier exit time, without a regular-boundary or no-atom
assumption. Finite upper-grid stopping events and continuous bounded
heat tests are passed to the limit by dominated convergence. Draft. -/
noncomputable section
open scoped BoundedContinuousFunction
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory Function

def physicalPos {n : ℕ} (x : Spatial n) (t : ℝ≥0) (p : SpatialPath n) :=
  x+√(2:ℝ) • p t

theorem physicalPos_variable_measurable {n : ℕ} (x : Spatial n)
    {T : SpatialPath n→ℝ≥0} (hT : Measurable T) :
    Measurable (fun p=>physicalPos x (T p) p) := by
  have hEval : Measurable (fun w : SpatialPath n×ℝ≥0=>w.1 w.2) :=
    continuous_eval.measurable
  have h : Measurable (fun p : SpatialPath n=>p (T p)) :=
    hEval.comp (measurable_id.prodMk hT)
  unfold physicalPos
  exact measurable_const.add (h.const_smul (√(2:ℝ)))

theorem exitNNReal_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) :
    Measurable (fun p=>(exitTime c Ω z p).toNNReal) :=
  ENNReal.measurable_toNNReal.comp (exitTime_measurable hΩ z)

def exitHeatTest {n : ℕ} (φ : Spatial n→ᵇ ℝ) (x : Spatial n) (t : ℝ≥0)
    (T : SpatialPath n→ℝ≥0) (p : SpatialPath n) :=
  heatTest φ (physicalPos x (T p) p) (t-T p)

theorem exitHeatTest_measurable {n : ℕ} (φ : Spatial n→ᵇ ℝ) (x : Spatial n)
    (t : ℝ≥0) {T : SpatialPath n→ℝ≥0} (hT : Measurable T) :
    Measurable (exitHeatTest φ x t T) := by
  let G (p : SpatialPath n) : Spatial n×ℝ≥0 := (physicalPos x (T p) p,t-T p)
  let V (w : Spatial n×ℝ≥0) := heatTest φ w.1 w.2
  have hG : Measurable G :=
    (physicalPos_variable_measurable x hT).prodMk (measurable_const.sub hT)
  have hV : Measurable V := (heatTest_continuous φ).measurable
  change Measurable (V∘G)
  exact hV.comp hG

theorem exitHeatTest_norm_le {n : ℕ} (φ : Spatial n→ᵇ ℝ) (x : Spatial n)
    (t : ℝ≥0) (T : SpatialPath n→ℝ≥0) (p : SpatialPath n) :
    ‖exitHeatTest φ x t T p‖≤‖φ‖ := heatTest_norm_le _ _ _

theorem exitHeatTest_tendsto_of_time_tendsto {n : ℕ} (φ : Spatial n→ᵇ ℝ) (x : Spatial n)
    (t : ℝ≥0) (p : SpatialPath n) {T : ℕ→ℝ≥0} {u : ℝ≥0}
    (hT : Tendsto T atTop (𝓝 u)) :
    Tendsto (fun N=>heatTest φ (physicalPos x (T N) p) (t-T N)) atTop
      (𝓝 (heatTest φ (physicalPos x u p) (t-u))) := by
  have h := (p.continuous.tendsto u).comp hT
  have hX : Tendsto (fun N=>physicalPos x (T N) p) atTop (𝓝 (physicalPos x u p)) := by
    unfold physicalPos
    exact tendsto_const_nhds.add (h.const_smul (√(2:ℝ)))
  let U (a : ℝ≥0) := t-a
  have hU : Continuous U := continuous_const.sub continuous_id
  have htime : Tendsto (fun N=>t-T N) atTop (𝓝 (t-u)) :=
    (hU.tendsto u).comp hT
  let V (w : Spatial n×ℝ≥0) := heatTest φ w.1 w.2
  have hV : Continuous V := heatTest_continuous φ
  let W (N : ℕ) : Spatial n×ℝ≥0 := (physicalPos x (T N) p,t-T N)
  have hW : Tendsto W atTop (𝓝 (physicalPos x u p,t-u)) := hX.prodMk_nhds htime
  change Tendsto (V∘W) atTop (𝓝 (V (physicalPos x u p,t-u)))
  exact (hV.tendsto _).comp hW

/-- Actual finite upper-grid Markov equality. No independent
increment at a random time has been assumed in this argument. -/
theorem actual_exitGrid_markov {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) (z : SpaceTime n) (x : Spatial n)
    {t : ℝ≥0} (ht : 0<t) (φ : Spatial n→ᵇ ℝ) (N : ℕ) :
    (∫ p in exitGridCovered c Ω z t N,φ (physicalPos x t p) ∂P)=
      ∫ p in exitGridCovered c Ω z t N,exitHeatTest φ x t (exitGridApprox c Ω z t N) p ∂P := by
  letI := hP.probability
  let F (p : SpatialPath n) := φ (physicalPos x t p)
  let G := exitHeatTest φ x t (exitGridApprox c Ω z t N)
  have hF : Measurable F := φ.continuous.measurable.comp
    (physicalPos_variable_measurable x measurable_const)
  have hG : Measurable G := exitHeatTest_measurable φ x t (exitGridApprox_measurable hΩ z t N)
  have hFi : Integrable F P := Integrable.of_bound hF.aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun _=>φ.norm_coe_le_norm _)
  have hGi : Integrable G P := Integrable.of_bound hG.aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun _=>exitHeatTest_norm_le _ _ _ _ _)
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
  let u := t-s
  have hs : s<t := exitGridTime_lt_end ht hj'.2
  have hu : 0<u := tsub_pos_of_lt hs
  have hsu : s+u=t := add_tsub_cancel_of_le hs.le
  obtain ⟨B,hB,he⟩ := exitGridCell_past (c:=c) hΩ hC z t N j
  have hm := deterministic_markov_heatTest hP x s hu φ hB
  have hm' : (∫ p in exitGridCell c Ω z t N j,F p ∂P)=
      ∫ p in exitGridCell c Ω z t N j,heatTest φ (physicalPos x s p) u ∂P := by
    rw [he]
    change (∫ p in coordPast s ⁻¹' B,φ (physicalPos x t p) ∂P)=_
    simpa [physicalPos,hsu] using hm
  rw [hm']
  apply setIntegral_congr_fun (exitGridCell_measurable hΩ z t N j)
  intro p hp
  change heatTest φ (physicalPos x s p) u=
    heatTest φ (physicalPos x (exitGridApprox c Ω z t N p) p) (t-exitGridApprox c Ω z t N p)
  rw [exitGridApprox_on_cell ht hj' hp]

/-- Strong Markov theorem at the true exit, in the exact strict
preterminal form used in the definition of the surviving density.
The full finite measure identity follows by testing all bounded
continuous functions, not by a boundary smoothness premise. -/
theorem actual_stopped_markov_strict {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    (x : Spatial n) {t : ℝ≥0} (ht : 0<t) (φ : Spatial n→ᵇ ℝ) :
    (∫ p in {q | exitTime c Ω z q<(t:ℝ≥0∞)},φ (physicalPos x t p) ∂P)=
      ∫ p in {q | exitTime c Ω z q<(t:ℝ≥0∞)},
      exitHeatTest φ x t (fun q=>(exitTime c Ω z q).toNNReal) p ∂P := by
  letI := hP.probability
  let S : Set (SpatialPath n) := {p | 0<exitTime c Ω z p ∧ exitTime c Ω z p<(t:ℝ≥0∞)}
  let A (N : ℕ) := exitGridCovered c Ω z t N
  let F (p : SpatialPath n) := φ (physicalPos x t p)
  let G (p : SpatialPath n) := exitHeatTest φ x t (fun q=>(exitTime c Ω z q).toNNReal) p
  let Gₙ (N : ℕ) := exitHeatTest φ x t (exitGridApprox c Ω z t N)
  have hS : MeasurableSet S := (measurableSet_lt measurable_const (exitTime_measurable hΩ z)).inter
    (measurableSet_lt (exitTime_measurable hΩ z) measurable_const)
  have hA (N : ℕ) : MeasurableSet (A N) := exitGridCovered_measurable hΩ z t N
  have hF : Measurable F := φ.continuous.measurable.comp
    (physicalPos_variable_measurable x measurable_const)
  have hG (N : ℕ) : Measurable (Gₙ N) := exitHeatTest_measurable φ x t (exitGridApprox_measurable hΩ z t N)
  have hFconv : Tendsto (fun N=>∫ p,(A N).indicator F p ∂P) atTop (𝓝 (∫ p,S.indicator F p ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>‖φ‖)
    · exact fun N=>(hF.indicator (hA N)).aestronglyMeasurable
    · exact integrable_const _
    · intro N
      exact ae_of_all _ fun p=>by
        by_cases hp:p∈A N
        · simpa [hp,F] using φ.norm_coe_le_norm (physicalPos x t p)
        · simp [hp]
    · exact ae_of_all _ fun p=>by
        by_cases hp:p∈S
        · have he := exitGridCovered_eventually ht p hp.1 hp.2
          rw [indicator_of_mem hp]
          have hEq : (fun N=>(A N).indicator F p)=ᶠ[atTop](fun _ : ℕ=>F p) := by
            filter_upwards [he] with N hN
            exact indicator_of_mem hN F
          exact (tendsto_congr' hEq).mpr tendsto_const_nhds
        · have h : ∀ N,p∉A N := fun N hN=>hp (exitGridCovered_subset_strict ht N hN)
          simp [h,hp,tendsto_const_nhds]
  have hGconv : Tendsto (fun N=>∫ p,(A N).indicator (Gₙ N) p ∂P) atTop (𝓝 (∫ p,S.indicator G p ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>‖φ‖)
    · exact fun N=>((hG N).indicator (hA N)).aestronglyMeasurable
    · exact integrable_const _
    · intro N
      exact ae_of_all _ fun p=>by
        by_cases hp:p∈A N
        · rw [indicator_of_mem hp]
          exact exitHeatTest_norm_le _ _ _ _ _
        · simp [hp]
    · exact ae_of_all _ fun p=>by
        by_cases hp:p∈S
        · have he := exitGridCovered_eventually ht p hp.1 hp.2
          rw [indicator_of_mem hp]
          have hT := exitGridApprox_tendsto ht p hp.1 hp.2
          have hh := exitHeatTest_tendsto_of_time_tendsto φ x t p hT
          have hEq : (fun N=>(A N).indicator (Gₙ N) p)=ᶠ[atTop](fun N=>Gₙ N p) := by
            filter_upwards [he] with N hN
            exact indicator_of_mem hN _
          exact (tendsto_congr' hEq).mpr hh
        · have h : ∀ N,p∉A N := fun N hN=>hp (exitGridCovered_subset_strict ht N hN)
          simp [h,hp,tendsto_const_nhds]
  have heq : (fun N=>∫ p,(A N).indicator F p ∂P)=(fun N=>∫ p,(A N).indicator (Gₙ N) p ∂P) := by
    funext N
    rw [integral_indicator (hA N),integral_indicator (hA N)]
    exact actual_exitGrid_markov hP hΩ hC z x ht φ N
  rw [heq] at hFconv
  have hh := tendsto_nhds_unique hFconv hGconv
  let E : Set (SpatialPath n) := {q | exitTime c Ω z q<(t:ℝ≥0∞)}
  have hE : MeasurableSet E := measurableSet_lt (exitTime_measurable hΩ z) measurable_const
  have hmem : ∀ᵐ p ∂P,p∈S↔p∈E := by
    filter_upwards [wiener_zero_ae hP] with p hp
    have hp0 := exitTime_pos_of_start_inside (c:=c) hΩ hz hp
    simp [S,E,hp0]
  rw [←integral_indicator hE,←integral_indicator hE]
  change (∫ p,E.indicator F p ∂P)=∫ p,E.indicator G p ∂P
  have hEq (H : SpatialPath n→ℝ) : E.indicator H=ᵐ[P] S.indicator H := by
    filter_upwards [hmem] with p hp
    by_cases h:p∈S
    · rw [indicator_of_mem (hp.mp h),indicator_of_mem h]
    · have h' : p∉E := fun hp'=>h (hp.mpr hp')
      rw [indicator_of_notMem h',indicator_of_notMem h]
  calc
    _=∫ p,S.indicator F p ∂P := integral_congr_ae (hEq F)
    _=∫ p,S.indicator G p ∂P := hh
    _=∫ p,E.indicator G p ∂P := integral_congr_ae (hEq G).symm

end Caloric.Actual
