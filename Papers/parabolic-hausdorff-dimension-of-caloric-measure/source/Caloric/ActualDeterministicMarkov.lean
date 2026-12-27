import Caloric.ActualPastEvents
import Caloric.ActualHeatKernel
import Mathlib.Probability.Independence.Basic

/-! Genuine deterministic Markov transitions for physical Brownian
paths, including the complete finite-time past event. The tensor
independence receiver groups independent coordinate pairs by actual
product measures, not independence assumptions on the exit. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory

section GroupCoordinates
variable {ι Ω A B : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι→Ω→A} {Y : ι→Ω→B}

/-- Independent rows of independent pairs may be regrouped by the
two coordinates. This is exact independence on arbitrary measurable
output spaces, not just covariance cancellation. -/
theorem indepFun_regroup_actual (hX : ∀i,Measurable (X i))
    (hY : ∀i,Measurable (Y i))
    (hPairs : iIndepFun (fun i ω=>(X i ω,Y i ω)) P)
    (hXY : ∀ i,IndepFun (X i) (Y i) P) :
    IndepFun (fun ω i=>X i ω) (fun ω i=>Y i ω) P := by
  let H (ω : Ω) (i : ι) := (X i ω,Y i ω)
  let U (ω : Ω) (i : ι) := X i ω
  let V (ω : Ω) (i : ι) := Y i ω
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B ι
  have hH : Measurable H := measurable_pi_iff.mpr (fun i=>(hX i).prodMk (hY i))
  have hU : Measurable U := measurable_pi_iff.mpr hX
  have hV : Measurable V := measurable_pi_iff.mpr hY
  have hmH : Measure.map H P=Measure.pi (fun i=>(Measure.map (X i) P).prod (Measure.map (Y i) P)) := by
    change Measure.map (fun ω i=>(X i ω,Y i ω)) P=_
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i=>((hX i).prodMk (hY i)).aemeasurable)).mp hPairs]
    congr 1
    funext i
    exact (hXY i).map_prod_eq_prod_map_map (hX i).aemeasurable (hY i).aemeasurable
  have hIX : iIndepFun X P := by
    simpa [Function.comp_def] using hPairs.comp (fun _=>Prod.fst) (fun _=>measurable_fst)
  have hIY : iIndepFun Y P := by
    simpa [Function.comp_def] using hPairs.comp (fun _=>Prod.snd) (fun _=>measurable_snd)
  have hmU : Measure.map U P=Measure.pi (fun i=>Measure.map (X i) P) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i=>(hX i).aemeasurable)).1 hIX
  have hmV : Measure.map V P=Measure.pi (fun i=>Measure.map (Y i) P) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i=>(hY i).aemeasurable)).1 hIY
  letI (i : ι) : IsProbabilityMeasure (Measure.map (X i) P) := by
    exact (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).2 inferInstance
  letI (i : ι) : IsProbabilityMeasure (Measure.map (Y i) P) := by
    exact (Measure.isProbabilityMeasure_map_iff (hY i).aemeasurable).2 inferInstance
  change IndepFun U V P
  apply (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).2
  have he : (fun ω=>(U ω,V ω))=e∘H := rfl
  rw [he,←Measure.map_map e.measurable hH,hmH,hmU,hmV]
  exact (measurePreserving_arrowProdEquivProdArrow A B ι
    (fun i=>Measure.map (X i) P) (fun i=>Measure.map (Y i) P)).map_eq

end GroupCoordinates

def realPathShift (s : ℝ≥0) (p : RealPath) : RealPath where
  toFun := fun t=>p (s+t)-p s
  continuous_toFun := (p.continuous.comp (continuous_const.add continuous_id)).sub continuous_const

def spatialPathShift {n : ℕ} (s : ℝ≥0) (p : SpatialPath n) : SpatialPath n where
  toFun := fun t=>p (s+t)-p s
  continuous_toFun := (p.continuous.comp (continuous_const.add continuous_id)).sub continuous_const

theorem realPathShift_measurable (s : ℝ≥0) : Measurable (realPathShift s) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval (s+t)).sub (ContinuousMap.measurable_eval s)

theorem spatialPathShift_measurable {n : ℕ} (s : ℝ≥0) :
    Measurable (@spatialPathShift n s) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval (s+t)).sub (ContinuousMap.measurable_eval s)

theorem scalarPath_shift {n : ℕ} (s : ℝ≥0) (i : Fin n) (p : SpatialPath n) :
    scalarPath i (spatialPathShift s p)=realPathShift s (scalarPath i p) := by
  ext t
  rfl

/-- The shifted actual process is again standard Wiener under the
pushforward measure, on continuous path space. -/
theorem wienerLaw_shift {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P) (s : ℝ≥0) :
    WienerLaw (Measure.map (spatialPathShift s) P) := by
  letI := hP.probability
  have hm := spatialPathShift_measurable (n:=n) s
  letI : IsProbabilityMeasure (Measure.map (spatialPathShift s) P) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨inferInstance,?_,?_⟩
  · intro i
    have hShift := (hP.scalarBrownian i).toIsPreBrownianReal.shift s
    constructor
    · constructor
      intro I
      let f (p : SpatialPath n) := I.restrict (fun t=>p t i)
      have hf : Measurable f := measurable_pi_iff.mpr (fun t=>by
        exact (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp
          (ContinuousMap.measurable_eval (t:ℝ≥0)))
      refine ⟨hf.aemeasurable,?_⟩
      change Measure.map f (Measure.map (spatialPathShift s) P)=_
      rw [Measure.map_map hf hm]
      have hcomp : f∘spatialPathShift s=(fun p : SpatialPath n=>I.restrict (fun t=>p (s+t) i-p s i)) := by
        funext p t
        rfl
      rw [hcomp]
      exact (hShift.hasLaw I).map_eq
    · exact ae_of_all _ fun p=>(scalarPath i p).continuous
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n=>(scalarPath_measurable i).aemeasurable)).mpr
    have hcomp : (fun p : SpatialPath n=>fun i : Fin n=>scalarPath i p)∘spatialPathShift s=
        (fun p i=>realPathShift s (scalarPath i p)) := by
      funext p i
      exact scalarPath_shift s i p
    rw [Measure.map_map (measurable_pi_iff.mpr scalarPath_measurable) hm,hcomp]
    have hI := hP.independent.comp (fun _=>realPathShift s) (fun _=>realPathShift_measurable s)
    change Measure.map (fun p i=>(realPathShift s∘scalarPath i) p) P=_
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n=>
      ((realPathShift_measurable s).comp (scalarPath_measurable i)).aemeasurable)).mp hI]
    congr 1
    funext i
    rw [Measure.map_map (scalarPath_measurable i) hm]
    congr 1

def coordIncrement {n : ℕ} (s u : ℝ≥0) (p : SpatialPath n) : Fin n→ℝ :=
  fun i=>p (s+u) i-p s i

theorem coordIncrement_measurable {n : ℕ} (s u : ℝ≥0) :
    Measurable (@coordIncrement n s u) := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun p : SpatialPath n=>p (s+u) i-p s i)
  let h := (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable
  exact (h.comp (ContinuousMap.measurable_eval (s+u))).sub
    (h.comp (ContinuousMap.measurable_eval s))

/-- Actual future deterministic increment independent of the entire
past through s. This supports arbitrary measurable finite-exit events
from ActualPastEvents, not just cylinder events of finitely many
Brownian coordinates. -/
theorem actual_increment_indep_past {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) (s u : ℝ≥0) :
    IndepFun (coordIncrement s u) (coordPast s) P := by
  letI := hP.probability
  let X (i : Fin n) (p : SpatialPath n) := p (s+u) i-p s i
  let Y (i : Fin n) (p : SpatialPath n) (t : PastClock s) := p t.val i
  have hX (i : Fin n) : Measurable (X i) :=
    (measurable_pi_apply i).comp (coordIncrement_measurable s u)
  have hY (i : Fin n) : Measurable (Y i) :=
    (measurable_pi_apply i).comp (coordPast_measurable s)
  have hXY (i : Fin n) : IndepFun (X i) (Y i) P := by
    have h := (hP.scalarBrownian i).toIsPreBrownianReal.indepFun_shift s
    exact h.comp (measurable_pi_apply u) measurable_id
  let G (i : Fin n) (p : RealPath) : ℝ×(PastClock s→ℝ) :=
    (p (s+u)-p s,fun t=>p t.val)
  have hG (i : Fin n) : Measurable (G i) := by
    unfold G
    exact ((ContinuousMap.measurable_eval (s+u)).sub (ContinuousMap.measurable_eval s)).prodMk
      (measurable_pi_iff.mpr (fun t=>ContinuousMap.measurable_eval t.val))
  have hPairs : iIndepFun (fun i p=>(X i p,Y i p)) P :=
    hP.independent.comp G hG
  exact indepFun_regroup_actual hX hY hPairs hXY

/-- Exact physical generator-Δ independent-increment heat law, for
arbitrary positive deterministic increments. -/
theorem actual_increment_heatLaw {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) (s : ℝ≥0) {u : ℝ≥0} (hu : 0<u) :
    Measure.map (fun p : SpatialPath n=>√(2:ℝ) • (p (s+u)-p s)) P=
      (volume : Measure (Spatial n)).withDensity
        (fun y=>ENNReal.ofReal (heatKernel y (u:ℝ))) := by
  let Q := Measure.map (spatialPathShift s) P
  have hQ : WienerLaw Q := wienerLaw_shift hP s
  have h := freePosition_heatLaw hQ (0:Spatial n) hu
  have hF : Measurable (fun p : SpatialPath n=>(0:Spatial n)+√(2:ℝ) • p u) := by
    change Measurable ((fun _ : SpatialPath n=>(0:Spatial n))+
      (√(2:ℝ) • (fun p : SpatialPath n=>p u)))
    exact measurable_const.add ((ContinuousMap.measurable_eval u).const_smul (√(2:ℝ)))
  unfold Q at h
  rw [Measure.map_map hF (spatialPathShift_measurable s)] at h
  simpa [Function.comp_def,spatialPathShift] using h

end Caloric.Actual
