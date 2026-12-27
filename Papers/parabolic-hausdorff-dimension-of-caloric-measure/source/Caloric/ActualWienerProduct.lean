import Caloric.ActualBrownianContinuity
import Caloric.ActualFirstExit
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! Assemble independent continuous one-dimensional Brownian paths
into the standard n-dimensional Brownian law. Draft, no existence
assumption for the final construction. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open MeasureTheory ProbabilityTheory Set Filter

def pathFromCoords {n : ℕ} (p : Fin n→RealPath) : SpatialPath n where
  toFun := fun t=>WithLp.toLp 2 (fun i=>p i t)
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i=>(p i).continuous)

@[simp] theorem pathFromCoords_apply {n : ℕ} (p : Fin n→RealPath)
    (t : ℝ≥0) (i : Fin n) : pathFromCoords p t i=p i t := rfl

@[simp] theorem scalarPath_pathFromCoords {n : ℕ} (p : Fin n→RealPath)
    (i : Fin n) : scalarPath i (pathFromCoords p)=p i := by
  ext t
  rfl

theorem pathFromCoords_measurable {n : ℕ} :
    Measurable (@pathFromCoords n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have h : Measurable (fun p : Fin n→RealPath=>fun i=>p i t) :=
    measurable_pi_iff.mpr fun i=>(ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  exact (PiLp.continuous_toLp 2 _).measurable.comp h

def productRealWiener (n : ℕ) : Measure (Fin n→RealPath) :=
  Measure.pi (fun _=>realWienerMeasure)

instance (n : ℕ) : IsProbabilityMeasure (productRealWiener n) := by
  unfold productRealWiener
  infer_instance

def wienerMeasure (n : ℕ) : Measure (SpatialPath n) :=
  Measure.map pathFromCoords (productRealWiener n)

instance (n : ℕ) : IsProbabilityMeasure (wienerMeasure n) := by
  unfold wienerMeasure
  exact (Measure.isProbabilityMeasure_map_iff pathFromCoords_measurable.aemeasurable).2 inferInstance

theorem scalarPath_wiener_map (n : ℕ) (i : Fin n) :
    Measure.map (scalarPath i) (wienerMeasure n)=realWienerMeasure := by
  unfold wienerMeasure
  rw [Measure.map_map (scalarPath_measurable i) pathFromCoords_measurable]
  have h : (scalarPath i)∘pathFromCoords=(fun p : Fin n→RealPath=>p i) := by
    funext p
    exact scalarPath_pathFromCoords p i
  rw [h,productRealWiener]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n=>realWienerMeasure) i).map_eq

/-- Every coordinate is an actual standard Brownian motion under the
constructed canonical continuous path measure. -/
theorem scalar_wiener_brownian (n : ℕ) (i : Fin n) :
    IsBrownianReal (fun t (p : SpatialPath n)=>p t i) (wienerMeasure n) := by
  constructor
  · constructor
    intro I
    let f (p : RealPath) := I.restrict (fun t=>p t)
    have hf : Measurable f := measurable_pi_iff.mpr (fun i=>ContinuousMap.measurable_eval (i:ℝ≥0))
    have hcomp : (fun p : SpatialPath n=> I.restrict (fun t=>p t i))=
        f∘scalarPath i := rfl
    rw [hcomp]
    refine ⟨(hf.comp (scalarPath_measurable i)).aemeasurable,?_⟩
    rw [←Measure.map_map hf (scalarPath_measurable i),scalarPath_wiener_map]
    exact (realWiener_brownian.hasLaw I).map_eq
  · exact ae_of_all _ fun p=>(scalarPath i p).continuous

theorem wienerLaw_actual (n : ℕ) : WienerLaw (wienerMeasure n) := by
  refine ⟨inferInstance,scalar_wiener_brownian n,?_⟩
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n=>
    (scalarPath_measurable i).aemeasurable)).mpr
  simp_rw [scalarPath_wiener_map]
  unfold wienerMeasure
  have hm : Measurable (fun p : SpatialPath n=>fun i : Fin n=>scalarPath i p) :=
    measurable_pi_iff.mpr scalarPath_measurable
  rw [Measure.map_map hm pathFromCoords_measurable]
  have hcomp : (fun p : SpatialPath n=>fun i : Fin n=>scalarPath i p)∘pathFromCoords=id := by
    funext p i
    exact scalarPath_pathFromCoords p i
  rw [hcomp,Measure.map_id,productRealWiener]

end Caloric.Actual
