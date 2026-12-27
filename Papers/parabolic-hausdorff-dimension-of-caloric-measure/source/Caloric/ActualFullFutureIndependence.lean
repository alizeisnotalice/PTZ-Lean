import Caloric.ActualDeterministicMarkov
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Projective

/-! Draft whole-path Markov independence of the genuine continuous
future, needed by the trial/release and killing kernels. The existing
strict stopped receiver handles a single position; this strengthens
the deterministic independence to the full future sigma-field. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory

def coordFullFuture {n : ℕ} (s : ℝ≥0) (p : SpatialPath n) : Fin n→ℝ≥0→ℝ :=
  fun i t=>p (s+t) i-p s i

theorem coordFullFuture_measurable {n : ℕ} (s : ℝ≥0) :
    Measurable (@coordFullFuture n s) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro t
  exact (measurable_pi_apply i).comp (coordIncrement_measurable s t)

theorem actual_full_future_indep_raw_past {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) (s : ℝ≥0) :
    IndepFun (coordFullFuture s) (coordPast s) P := by
  letI := hP.probability
  let X (i : Fin n) (p : SpatialPath n) (t : ℝ≥0) := p (s+t) i-p s i
  let Y (i : Fin n) (p : SpatialPath n) (t : PastClock s) := p t.val i
  have hX (i : Fin n) : Measurable (X i) :=
    (measurable_pi_apply i).comp (coordFullFuture_measurable s)
  have hY (i : Fin n) : Measurable (Y i) :=
    (measurable_pi_apply i).comp (coordPast_measurable s)
  have hXY (i : Fin n) : IndepFun (X i) (Y i) P :=
    (hP.scalarBrownian i).toIsPreBrownianReal.indepFun_shift s
  let G (i : Fin n) (p : RealPath) : (ℝ≥0→ℝ)×(PastClock s→ℝ) :=
    (fun t=>p (s+t)-p s,fun t=>p t.val)
  have hG (i : Fin n) : Measurable (G i) := by
    unfold G
    exact (measurable_pi_iff.mpr (fun t=>(ContinuousMap.measurable_eval (s+t)).sub
      (ContinuousMap.measurable_eval s))).prodMk
      (measurable_pi_iff.mpr (fun t=>ContinuousMap.measurable_eval t.val))
  have hPairs : iIndepFun (fun i p=>(X i p,Y i p)) P :=
    hP.independent.comp G hG
  exact indepFun_regroup_actual hX hY hPairs hXY

theorem spatialPathShift_comap_le_full_future {n : ℕ} (s : ℝ≥0) :
    (inferInstance : MeasurableSpace (SpatialPath n)).comap (spatialPathShift s)≤
      (inferInstance : MeasurableSpace (Fin n→ℝ≥0→ℝ)).comap (coordFullFuture s) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  let F (q : Fin n→ℝ≥0→ℝ) : Spatial n := WithLp.toLp 2 (fun i=>q i t)
  have hF : Measurable F := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr (fun i=>(measurable_pi_apply t).comp (measurable_pi_apply i)))
  have h : (fun p : SpatialPath n=>spatialPathShift s p t)=F∘coordFullFuture s := by
    funext p;ext i;rfl
  change (inferInstance : MeasurableSpace (Spatial n)).comap
    (fun p : SpatialPath n=>spatialPathShift s p t)≤_
  rw [h,←MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (g:=coordFullFuture s) hF.comap_le

theorem actual_full_future_indep_past {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) (s : ℝ≥0) :
    IndepFun (spatialPathShift s) (coordPast s) P := by
  have h := actual_full_future_indep_raw_past hP s
  apply (IndepFun_iff (spatialPathShift s) (coordPast s) P).mpr
  intro A B hA hB
  exact h.meas_inter (spatialPathShift_comap_le_full_future s A hA) hB

/-- The continuous-path measurable structure is exactly the
comap of the raw function-space measurable structure. This proves
full Borel-law uniqueness from all genuine finite-dimensional
marginals without assuming continuity is measurable in the raw
uncountable product. -/
theorem realPath_comap_raw_coe :
    (inferInstance : MeasurableSpace RawBrownian).comap (fun p : RealPath=>fun t=>p t)=
      (inferInstance : MeasurableSpace RealPath) := by
  apply le_antisymm
  · exact (measurable_pi_iff.mpr (fun t=>ContinuousMap.measurable_eval t)).comap_le
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    apply iSup_le
    intro t
    have h := (measurable_pi_apply (X:=fun _ : ℝ≥0=>ℝ) t).comap_le
    simpa only [MeasurableSpace.comap_comp,Function.comp_def] using (MeasurableSpace.comap_mono (g:=fun p : RealPath=>fun t=>p t) h)

theorem realPath_measure_ext_raw {μ ν : Measure RealPath}
    (h : Measure.map (fun p : RealPath=>fun t=>p t) μ=
      Measure.map (fun p : RealPath=>fun t=>p t) ν) : μ=ν := by
  ext S hS
  have hs : MeasurableSet[(inferInstance : MeasurableSpace RawBrownian).comap
      (fun p : RealPath=>fun t=>p t)] S := by rwa [realPath_comap_raw_coe]
  obtain ⟨T,hT,rfl⟩ := hs
  have hm : Measurable (fun p : RealPath=>fun t=>p t) :=
    measurable_pi_iff.mpr ContinuousMap.measurable_eval
  have h' := congrArg (fun m : Measure RawBrownian=>m T) h
  rwa [Measure.map_apply hm hT,Measure.map_apply hm hT] at h'

theorem actual_realWiener_unique {Q : Measure RealPath}
    (hQ : IsBrownianReal (fun t p=>p t) Q) : Q=realWienerMeasure := by
  let F (p : RealPath) : RawBrownian := fun t=>p t
  have hm : Measurable F := measurable_pi_iff.mpr ContinuousMap.measurable_eval
  have hProj (Q : Measure RealPath) (hQ : IsBrownianReal (fun t p=>p t) Q) :
      IsProjectiveLimit (Measure.map F Q) BrownianReal.projectiveFamily := by
    intro I
    have hI : Measurable (I.restrict : RawBrownian→(I→ℝ)) :=
      measurable_pi_iff.mpr fun i=>measurable_pi_apply (i:ℝ≥0)
    rw [Measure.map_map hI hm]
    exact (hQ.hasLaw I).map_eq
  apply realPath_measure_ext_raw
  exact (hProj Q hQ).unique (hProj _ realWiener_brownian)

theorem actual_wiener_unique {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) : P=wienerMeasure n := by
  letI := hP.probability
  let F (p : SpatialPath n) := fun i=>scalarPath i p
  have hm : Measurable F := measurable_pi_iff.mpr scalarPath_measurable
  have hSc (i : Fin n) : IsBrownianReal (fun t p=>p t) (Measure.map (scalarPath i) P) := by
    constructor
    · constructor
      intro I
      let f (p : RealPath) := I.restrict (fun t=>p t)
      have hf : Measurable f := measurable_pi_iff.mpr (fun i=>ContinuousMap.measurable_eval (i:ℝ≥0))
      refine ⟨hf.aemeasurable,?_⟩
      rw [Measure.map_map hf (scalarPath_measurable i)]
      exact ((hP.scalarBrownian i).hasLaw I).map_eq
    · exact ae_of_all _ fun p=>p.continuous
  have hMap : Measure.map F P=productRealWiener n := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i=>(scalarPath_measurable i).aemeasurable)).mp hP.independent]
    unfold productRealWiener
    congr 1
    funext i
    exact actual_realWiener_unique (hSc i)
  have hComp : pathFromCoords∘F=id := by
    funext p
    ext t i
    rfl
  rw [←Measure.map_id (μ:=P),←hComp,←Measure.map_map pathFromCoords_measurable hm,hMap]
  rfl

theorem actual_shift_law_canonical {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) (s : ℝ≥0) :
    Measure.map (spatialPathShift s) P=wienerMeasure n :=
  actual_wiener_unique (wienerLaw_shift hP s)

end Caloric.Actual
