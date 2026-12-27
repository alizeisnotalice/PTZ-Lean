import Caloric.ActualDeterministicMarkov
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! True bounded-continuous Markov test identity at deterministic
times on every finite-past measurable event. The heat transition
expectation is proved jointly continuous also at time zero, for
passing to genuine stopping-time limits. Draft. -/
noncomputable section
open scoped BoundedContinuousFunction
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory

def heatTest {n : ℕ} (φ : Spatial n→ᵇ ℝ) (x : Spatial n) (u : ℝ≥0) : ℝ :=
  ∫ p : SpatialPath n,φ (x+√(2:ℝ) • p u) ∂wienerMeasure n

theorem heatTest_norm_le {n : ℕ} (φ : Spatial n→ᵇ ℝ) (x : Spatial n) (u : ℝ≥0) :
    ‖heatTest φ x u‖≤‖φ‖ := by
  unfold heatTest
  calc
    _≤∫ p : SpatialPath n,‖φ (x+√(2:ℝ) • p u)‖ ∂wienerMeasure n :=
      norm_integral_le_integral_norm _
    _≤∫ _ : SpatialPath n,‖φ‖ ∂wienerMeasure n := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun _=>norm_nonneg _
      · exact integrable_const _
      · exact ae_of_all _ fun p=>φ.norm_coe_le_norm _
    _=_ := by simp

theorem heatTest_continuous {n : ℕ} (φ : Spatial n→ᵇ ℝ) :
    Continuous (fun z : Spatial n×ℝ≥0=>heatTest φ z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold heatTest
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>‖φ‖)
  · exact Eventually.of_forall (fun w=>by
      have h : Measurable (fun p : SpatialPath n=>φ (w.1+√(2:ℝ) • p w.2)) :=
        φ.continuous.measurable.comp
          (by
            change Measurable ((fun _ : SpatialPath n=>w.1)+
              (√(2:ℝ) • fun p : SpatialPath n=>p w.2))
            exact measurable_const.add ((ContinuousMap.measurable_eval w.2).const_smul (√(2:ℝ))))
      exact h.aestronglyMeasurable)
  · exact Eventually.of_forall (fun _=>ae_of_all _ fun _=>φ.norm_coe_le_norm _)
  · exact integrable_const _
  · exact ae_of_all _ fun p=> (φ.continuous.comp
      (continuous_fst.add ((p.continuous.comp continuous_snd).const_smul (√(2:ℝ))))).continuousAt

theorem heatTest_zero {n : ℕ} (φ : Spatial n→ᵇ ℝ) (x : Spatial n) :
    heatTest φ x 0=φ x := by
  unfold heatTest
  have h : (fun p : SpatialPath n=>φ (x+√(2:ℝ) • p 0))=ᵐ[wienerMeasure n] (fun _=>φ x) := by
    filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
    simp [hp]
  rw [integral_congr_ae h,integral_const]
  simp

def physicalIncrement {n : ℕ} (s u : ℝ≥0) (p : SpatialPath n) : Spatial n :=
  √(2:ℝ) • (p (s+u)-p s)

theorem physicalIncrement_measurable {n : ℕ} (s u : ℝ≥0) :
    Measurable (@physicalIncrement n s u) := by
  change Measurable (√(2:ℝ) •
    ((fun p : SpatialPath n=>p (s+u))-(fun p : SpatialPath n=>p s)))
  exact ((ContinuousMap.measurable_eval (s+u)).sub
    (ContinuousMap.measurable_eval s)).const_smul (√(2:ℝ))

theorem physicalIncrement_indep_past {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) (s u : ℝ≥0) :
    IndepFun (physicalIncrement s u) (coordPast s) P := by
  let f (a : Fin n→ℝ) : Spatial n := √(2:ℝ) • WithLp.toLp 2 a
  have hf : Measurable f := ((PiLp.continuous_toLp 2 _).const_smul (√(2:ℝ))).measurable
  have he : physicalIncrement s u=f∘coordIncrement s u := by funext p;ext i;rfl
  rw [he]
  exact (actual_increment_indep_past hP s u).comp hf measurable_id

theorem physicalIncrement_map_wiener {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) (s : ℝ≥0) {u : ℝ≥0} (hu : 0<u) :
    Measure.map (physicalIncrement s u) P=
      Measure.map (fun q : SpatialPath n=>√(2:ℝ) • q u) (wienerMeasure n) := by
  change Measure.map (fun p : SpatialPath n=>√(2:ℝ) • (p (s+u)-p s)) P=_
  rw [actual_increment_heatLaw hP s hu]
  simpa using (freePosition_heatLaw (wienerLaw_actual n) (0:Spatial n) hu).symm

def pastLast {n : ℕ} {s : ℝ≥0} (q : CoordinatePast n s) : Spatial n :=
  spatialPastFromCoord q ⟨s,Set.mem_Iic.mpr le_rfl⟩

theorem pastLast_measurable {n : ℕ} {s : ℝ≥0} : Measurable (@pastLast n s) :=
  past_eval_measurable ⟨s,Set.mem_Iic.mpr le_rfl⟩

theorem pastLast_coordPast {n : ℕ} (s : ℝ≥0) (p : SpatialPath n) : pastLast (coordPast s p)=p s :=
  spatialPastFromCoord_path p s ⟨s,Set.mem_Iic.mpr le_rfl⟩

set_option maxHeartbeats 600000 in
/-- For every genuine finite-time past event, integrate over physical
future position using the actual heat semigroup. This applies to
arbitrary domains and the exact hitting events already established. -/
theorem deterministic_markov_heatTest {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) (x : Spatial n) (s : ℝ≥0) {u : ℝ≥0} (hu : 0<u)
    (φ : Spatial n→ᵇ ℝ) {A : Set (CoordinatePast n s)} (hA : MeasurableSet A) :
    (∫ p in coordPast s ⁻¹' A,φ (x+√(2:ℝ) • p (s+u)) ∂P)=
      ∫ p in coordPast s ⁻¹' A,heatTest φ (x+√(2:ℝ) • p s) u ∂P := by
  letI := hP.probability
  let U := physicalIncrement (n:=n) s u
  let V := coordPast (n:=n) s
  have hU : Measurable U := physicalIncrement_measurable s u
  have hV : Measurable V := coordPast_measurable s
  have hUV := (physicalIncrement_indep_past hP s u).map_prod_eq_prod_map_map
    hU.aemeasurable hV.aemeasurable
  let F (w : Spatial n×CoordinatePast n s) :=
    (A.indicator (fun h=>φ (x+√(2:ℝ) • pastLast h+w.1))) w.2
  have hF : Measurable F := by
    have hbase : Measurable (fun w : Spatial n×CoordinatePast n s=>φ (x+√(2:ℝ) • pastLast w.2+w.1)) := by
      apply φ.continuous.measurable.comp
      exact (measurable_const.add ((pastLast_measurable.comp measurable_snd).const_smul (√(2:ℝ)))).add measurable_fst
    have he : F=(Prod.snd ⁻¹' A).indicator (fun w : Spatial n×CoordinatePast n s=>φ (x+√(2:ℝ) • pastLast w.2+w.1)) := by
      funext w
      by_cases hw:w.2∈A <;> simp [F,hw]
    rw [he]
    exact hbase.indicator (measurable_snd hA)
  let μ := Measure.map U P
  let ν := Measure.map V P
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have hInt : Integrable F (μ.prod ν) := Integrable.of_bound hF.aestronglyMeasurable ‖φ‖ (ae_of_all _ (fun w=>by
    by_cases hw:w.2∈A
    · simpa [F,hw] using φ.norm_coe_le_norm (x+√(2:ℝ) • pastLast w.2+w.1)
    · simp [F,hw]))
  have hstep : (∫ p,F (U p,V p) ∂P)=∫ h,∫ y,F (y,h) ∂μ ∂ν := by
    rw [←integral_map (hU.prodMk hV).aemeasurable hF.aestronglyMeasurable]
    change (∫ w,F w ∂Measure.map (fun p=>(physicalIncrement s u p,coordPast s p)) P)=_
    rw [hUV]
    exact integral_prod_symm F hInt
  have hleft : (fun p=>F (U p,V p))=(V ⁻¹' A).indicator
      (fun p=>φ (x+√(2:ℝ) • p (s+u))) := by
    funext p
    by_cases hp:V p∈A
    · simp only [F,indicator_of_mem hp,indicator_of_mem (show p∈V ⁻¹' A from hp)]
      congr 1
      rw [show pastLast (V p)=p s from pastLast_coordPast s p]
      unfold U physicalIncrement
      rw [smul_sub]
      abel
    · simp [F,hp]
  have hright (h : CoordinatePast n s) : (∫ y,F (y,h) ∂μ)=
      A.indicator (fun h=>heatTest φ (x+√(2:ℝ) • pastLast h) u) h := by
    by_cases hh:h∈A
    · simp only [F,indicator_of_mem hh]
      unfold μ U
      rw [physicalIncrement_map_wiener hP s hu]
      have hM : Measurable (fun q : SpatialPath n=>√(2:ℝ) • q u) := by
        change Measurable (√(2:ℝ) • (fun q : SpatialPath n=>q u))
        exact (ContinuousMap.measurable_eval u).const_smul (√(2:ℝ))
      let g (y : Spatial n) := φ (x+√(2:ℝ) • pastLast h+y)
      have hg : Measurable g := φ.continuous.measurable.comp (measurable_const.add measurable_id)
      change (∫ y,g y ∂Measure.map (fun q : SpatialPath n=>√(2:ℝ) • q u) (wienerMeasure n))=_
      rw [integral_map hM.aemeasurable hg.aestronglyMeasurable]
      rfl
    · simp [F,hh]
  rw [hleft,integral_indicator (hV hA),funext hright] at hstep
  have hh : Measurable (A.indicator (fun h=>heatTest φ (x+√(2:ℝ) • pastLast h) u)) := by
    let g (h : CoordinatePast n s) : Spatial n×ℝ≥0 := (x+√(2:ℝ) • pastLast h,u)
    let T (w : Spatial n×ℝ≥0) := heatTest φ w.1 w.2
    have hg : Measurable g := by
      exact (measurable_const.add (pastLast_measurable.const_smul (√(2:ℝ)))).prodMk measurable_const
    have hT : Measurable T := (heatTest_continuous φ).measurable
    change Measurable (A.indicator (T∘g))
    exact (hT.comp hg).indicator hA
  unfold ν at hstep
  rw [integral_map hV.aemeasurable hh.aestronglyMeasurable] at hstep
  have he : (fun p=>A.indicator (fun h=>heatTest φ (x+√(2:ℝ) • pastLast h) u) (V p))=
      (V ⁻¹' A).indicator (fun p=>heatTest φ (x+√(2:ℝ) • p s) u) := by
    funext p
    by_cases hp:V p∈A <;> simp [hp,V,pastLast_coordPast]
  rw [he,integral_indicator (hV hA)] at hstep
  exact hstep

end Caloric.Actual
