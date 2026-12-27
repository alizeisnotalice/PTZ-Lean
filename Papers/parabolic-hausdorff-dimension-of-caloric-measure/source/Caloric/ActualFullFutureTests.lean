import Caloric.ActualFullFutureIndependence
import Caloric.ActualStoppedMarkov
import Mathlib.Topology.CompactOpen

/-! Draft whole continuous future Markov identity at deterministic
times, with arbitrary bounded continuous tests of both state/time
and the entire future. This is a reusable prerequisite for the
random trial/release construction; no hitting-kernel assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory

theorem spatialPathShift_joint_continuous (n : ℕ) :
    Continuous (fun w : ℝ≥0×SpatialPath n=>spatialPathShift w.1 w.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry _
  change Continuous (fun w : (ℝ≥0×SpatialPath n)×ℝ≥0=>
    w.1.2 (w.1.1+w.2)-w.1.2 w.1.1)
  have hA : Continuous (fun w : (ℝ≥0×SpatialPath n)×ℝ≥0=>
      (w.1.2,w.1.1+w.2)) :=
    continuous_fst.snd.prodMk (continuous_fst.fst.add continuous_snd)
  have hB : Continuous (fun w : (ℝ≥0×SpatialPath n)×ℝ≥0=>
      (w.1.2,w.1.1)) := continuous_fst.snd.prodMk continuous_fst.fst
  exact (continuous_eval.comp hA).sub (continuous_eval.comp hB)

abbrev StopState (n : ℕ) := ℝ≥0×Spatial n
abbrev StopFrame (n : ℕ) := StopState n×SpatialPath n

def actualState {n : ℕ} (x : Spatial n) (p : SpatialPath n) (s : ℝ≥0) : StopState n :=
  (s,physicalPos x s p)

def actualFrame {n : ℕ} (x : Spatial n) (p : SpatialPath n) (s : ℝ≥0) : StopFrame n :=
  (actualState x p s,spatialPathShift s p)

theorem actualState_joint_continuous {n : ℕ} (x : Spatial n) :
    Continuous (fun w : SpatialPath n×ℝ≥0=>actualState x w.1 w.2) := by
  unfold actualState physicalPos
  exact continuous_snd.prodMk (continuous_const.add
    ((show Continuous (fun w : SpatialPath n×ℝ≥0=>w.1 w.2) from continuous_eval).const_smul (√(2:ℝ))))

theorem actualFrame_joint_continuous {n : ℕ} (x : Spatial n) :
    Continuous (fun w : SpatialPath n×ℝ≥0=>actualFrame x w.1 w.2) := by
  unfold actualFrame
  exact (actualState_joint_continuous x).prodMk
    ((spatialPathShift_joint_continuous n).comp continuous_swap)

def fullFutureTest {n : ℕ} (φ : StopFrame n→ᵇℝ) (z : StopState n) : ℝ :=
  ∫ q,φ (z,q) ∂wienerMeasure n

theorem fullFutureTest_norm_le {n : ℕ} (φ : StopFrame n→ᵇℝ) (z : StopState n) :
    ‖fullFutureTest φ z‖≤‖φ‖ := by
  unfold fullFutureTest
  simpa using (norm_integral_le_of_norm_le_const (μ:=wienerMeasure n) (f:=fun q=>φ (z,q)) (C:=‖φ‖)
    (ae_of_all _ fun q=>φ.norm_coe_le_norm (z,q)))

theorem fullFutureTest_continuous {n : ℕ} (φ : StopFrame n→ᵇℝ) :
    Continuous (fullFutureTest φ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold fullFutureTest
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>‖φ‖)
  · exact Eventually.of_forall fun w=>(φ.continuous.measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun w=>ae_of_all _ fun q=>φ.norm_coe_le_norm (w,q)
  · exact integrable_const _
  · exact ae_of_all _ fun q=>(φ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem deterministic_full_markov {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) (x : Spatial n) (s : ℝ≥0)
    (φ : StopFrame n→ᵇℝ) {A : Set (CoordinatePast n s)} (hA : MeasurableSet A) :
    (∫ p in coordPast s ⁻¹' A,φ (actualFrame x p s) ∂P)=
      ∫ p in coordPast s ⁻¹' A,fullFutureTest φ (actualState x p s) ∂P := by
  letI := hP.probability
  let U := spatialPathShift (n:=n) s
  let V := coordPast (n:=n) s
  have hU : Measurable U := spatialPathShift_measurable s
  have hV : Measurable V := coordPast_measurable s
  have hUV := (actual_full_future_indep_past hP s).map_prod_eq_prod_map_map
    hU.aemeasurable hV.aemeasurable
  let state (h : CoordinatePast n s) : StopState n := (s,x+√(2:ℝ) • pastLast h)
  have hstate : Measurable state := measurable_const.prodMk
    (measurable_const.add (pastLast_measurable.const_smul (√(2:ℝ))))
  let F (w : SpatialPath n×CoordinatePast n s) :=
    (A.indicator (fun h=>φ (state h,w.1))) w.2
  have hF : Measurable F := by
    have hbase : Measurable (fun w : SpatialPath n×CoordinatePast n s=>φ (state w.2,w.1)) :=
      φ.continuous.measurable.comp ((hstate.comp measurable_snd).prodMk measurable_fst)
    have he : F=(Prod.snd ⁻¹' A).indicator
      (fun w : SpatialPath n×CoordinatePast n s=>φ (state w.2,w.1)) := by
      funext w;by_cases h:w.2∈A <;> simp [F,h]
    rw [he]
    exact hbase.indicator (measurable_snd hA)
  let μ := Measure.map U P
  let ν := Measure.map V P
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have hInt : Integrable F (μ.prod ν) := Integrable.of_bound hF.aestronglyMeasurable ‖φ‖ (ae_of_all _ (fun w=>by
    by_cases hw:w.2∈A
    · simpa [F,hw] using φ.norm_coe_le_norm (state w.2,w.1)
    · simp [F,hw]))
  have hstep : (∫ p,F (U p,V p) ∂P)=∫ h,∫ q,F (q,h) ∂μ ∂ν := by
    rw [←integral_map (hU.prodMk hV).aemeasurable hF.aestronglyMeasurable]
    change (∫ w,F w ∂Measure.map (fun p=>(spatialPathShift s p,coordPast s p)) P)=_
    rw [hUV]
    exact integral_prod_symm F hInt
  have hState (p : SpatialPath n) : state (V p)=actualState x p s := by
    simp [state,actualState,physicalPos,V,pastLast_coordPast]
  have hleft : (fun p=>F (U p,V p))=(V ⁻¹' A).indicator
      (fun p=>φ (actualFrame x p s)) := by
    funext p
    by_cases hp:V p∈A <;> simp [F,hp,hState,actualFrame,U]
  have hright (h : CoordinatePast n s) : (∫ q,F (q,h) ∂μ)=
      A.indicator (fun h=>fullFutureTest φ (state h)) h := by
    by_cases hh:h∈A
    · simp only [F,indicator_of_mem hh]
      unfold μ U
      rw [actual_shift_law_canonical hP s]
      rfl
    · simp [F,hh]
  rw [hleft,integral_indicator (hV hA),funext hright] at hstep
  have hh : Measurable (A.indicator (fun h=>fullFutureTest φ (state h))) :=
    ((fullFutureTest_continuous φ).measurable.comp hstate).indicator hA
  unfold ν at hstep
  rw [integral_map hV.aemeasurable hh.aestronglyMeasurable] at hstep
  have he : (fun p=>A.indicator (fun h=>fullFutureTest φ (state h)) (V p))=
      (V ⁻¹' A).indicator (fun p=>fullFutureTest φ (actualState x p s)) := by
    funext p
    by_cases hp:V p∈A <;> simp [hp,hState]
  rw [he,integral_indicator (hV hA)] at hstep
  exact hstep

end Caloric.Actual
