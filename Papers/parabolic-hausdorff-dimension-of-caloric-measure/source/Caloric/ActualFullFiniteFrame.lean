import Caloric.ActualFullStoppedFrame

/-! Whole future law on the actual finite-exit restriction without
any bounded-horizon hypothesis. Approximate by strict finite horizons
and use bounded continuous tests on the full continuous-path space. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

theorem finiteExit_test_limit {n : ℕ} {P : Measure (SpatialPath n)} [IsFiniteMeasure P]
    {c : Clock} {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (z : SpaceTime n)
    {f : SpatialPath n→ℝ} (hf : Measurable f) {M : ℝ} (hM : 0≤M)
    (hBound : ∀ p,‖f p‖≤M) :
    Tendsto (fun j : ℕ=>∫ p in exitBefore c Ω z (j+1:ℝ≥0),f p ∂P) atTop
      (𝓝 (∫ p in finiteExitSet c Ω z,f p ∂P)) := by
  let A (j : ℕ) := exitBefore c Ω z (j+1:ℝ≥0)
  let S := finiteExitSet c Ω z
  have hA (j : ℕ) : MeasurableSet (A j) := exitBefore_measurable hΩ z _
  have hS : MeasurableSet S := finiteExitSet_measurable hΩ z
  change Tendsto (fun j=>∫ p in A j,f p ∂P) atTop (𝓝 (∫ p in S,f p ∂P))
  have he : (fun j=>∫ p in A j,f p ∂P)=(fun j=>∫ p,(A j).indicator f p ∂P) :=
    funext (fun j=>(integral_indicator (hA j)).symm)
  rw [he,←integral_indicator hS]
  apply tendsto_integral_of_dominated_convergence (fun _=>M)
  · exact fun j=>(hf.indicator (hA j)).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    exact ae_of_all _ fun p=>by
      by_cases h:p∈A j
      · simpa [h] using hBound p
      · simp [h,hM]
  · exact ae_of_all _ fun p=>by
      by_cases hp:p∈S
      · have hfin : exitTime c Ω z p≠⊤ := hp
        obtain ⟨k,hk⟩ := exists_nat_gt (exitTime c Ω z p).toReal
        have hlarge : ∀ᶠ j : ℕ in atTop,p∈A j := by
          filter_upwards [eventually_ge_atTop k] with j hj
          change exitTime c Ω z p<↑((j:ℝ≥0)+1)
          apply (ENNReal.toReal_lt_toReal hfin ENNReal.coe_ne_top).mp
          simp only [ENNReal.coe_toReal,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
          have hjR : (k:ℝ)≤j := by exact_mod_cast hj
          linarith
        have heq : (fun j=>(A j).indicator f p)=ᶠ[atTop](fun _=>f p) := by
          filter_upwards [hlarge] with j hj
          exact indicator_of_mem hj _
        rw [indicator_of_mem hp]
        exact (tendsto_congr' heq).mpr tendsto_const_nhds
      · have htop : exitTime c Ω z p=⊤ := by by_contra h;exact hp h
        have h : ∀ j,p∉A j := by
          intro j hj
          change exitTime c Ω z p<↑((j:ℝ≥0)+1) at hj
          rw [htop] at hj
          exact not_top_lt hj
        simp [hp,h]

theorem actual_stopped_full_markov_finite {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    (x : Spatial n) (φ : StopFrame n→ᵇℝ) :
    (∫ p in finiteExitSet c Ω z,φ (actualFrame x p (exitTime c Ω z p).toNNReal) ∂P)=
      ∫ p in finiteExitSet c Ω z,fullFutureTest φ (actualState x p (exitTime c Ω z p).toNNReal) ∂P := by
  letI := hP.probability
  let τ (p : SpatialPath n) := (exitTime c Ω z p).toNNReal
  let F (p : SpatialPath n) := φ (actualFrame x p (τ p))
  let G (p : SpatialPath n) := fullFutureTest φ (actualState x p (τ p))
  have hτ : Measurable τ := exitNNReal_measurable hΩ z
  have hF : Measurable F := φ.continuous.measurable.comp
    ((actualFrame_joint_continuous x).measurable.comp (measurable_id.prodMk hτ))
  have hG : Measurable G := (fullFutureTest_continuous φ).measurable.comp
    ((actualState_joint_continuous x).measurable.comp (measurable_id.prodMk hτ))
  have hL := finiteExit_test_limit (P:=P) (c:=c) hΩ z hF (norm_nonneg φ) (fun p=>φ.norm_coe_le_norm _)
  have hR := finiteExit_test_limit (P:=P) (c:=c) hΩ z hG (norm_nonneg φ) (fun p=>fullFutureTest_norm_le _ _)
  have he : (fun j : ℕ=>∫ p in exitBefore c Ω z (j+1:ℝ≥0),F p ∂P)=
      (fun j : ℕ=>∫ p in exitBefore c Ω z (j+1:ℝ≥0),G p ∂P) := by
    funext j
    exact actual_stopped_full_markov_strict hP hΩ hC hz x (by positivity) φ
  rw [he] at hL
  exact tendsto_nhds_unique hL hR

/-- Exact product law at every finite exit, all measurable future
events and actual stopped time/location. -/
theorem actual_stopped_full_frame_finite_law {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    (x : Spatial n) :
    let R := P.restrict (finiteExitSet c Ω z)
    let τ (p : SpatialPath n) := (exitTime c Ω z p).toNNReal
    Measure.map (fun p=>actualFrame x p (τ p)) R=
      (Measure.map (fun p=>actualState x p (τ p)) R).prod (wienerMeasure n) := by
  letI := hP.probability
  dsimp only
  let R := P.restrict (finiteExitSet c Ω z)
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
  exact actual_stopped_full_markov_finite hP hΩ hC hz x φ

end Caloric.Actual
