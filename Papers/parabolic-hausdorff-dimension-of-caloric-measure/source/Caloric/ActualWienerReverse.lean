import Caloric.ActualFullFutureIndependence
import Mathlib.Probability.Moments.Covariance

/-! Genuine reversal of a Brownian segment, extended after the end by
the independent later increments of the same Brownian path. The full
transformed path is again Wiener, proved by finite Gaussian laws and
the exact min-covariance. No bridge or reversal principle is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

def realPathReverseAt (T : ℝ≥0) (p : RealPath) : RealPath where
  toFun t := (p (T-t)-p T)+(p (max T t)-p T)
  continuous_toFun :=
    ((p.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).add
      ((p.continuous.comp (continuous_const.max continuous_id)).sub continuous_const)

def spatialPathReverseAt {n : ℕ} (T : ℝ≥0) (p : SpatialPath n) : SpatialPath n where
  toFun t := (p (T-t)-p T)+(p (max T t)-p T)
  continuous_toFun :=
    ((p.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).add
      ((p.continuous.comp (continuous_const.max continuous_id)).sub continuous_const)

theorem realPathReverseAt_measurable (T : ℝ≥0) :
    Measurable (realPathReverseAt T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval (T-t)).sub (ContinuousMap.measurable_eval T)).add
    ((ContinuousMap.measurable_eval (max T t)).sub (ContinuousMap.measurable_eval T))

theorem spatialPathReverseAt_measurable {n : ℕ} (T : ℝ≥0) :
    Measurable (@spatialPathReverseAt n T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval (T-t)).sub (ContinuousMap.measurable_eval T)).add
    ((ContinuousMap.measurable_eval (max T t)).sub (ContinuousMap.measurable_eval T))

theorem spatialPathReverseAt_apply_le {n : ℕ} {T t : ℝ≥0} (ht : t≤T)
    (p : SpatialPath n) : spatialPathReverseAt T p t=p (T-t)-p T := by
  simp [spatialPathReverseAt,max_eq_left ht]

theorem scalarPath_reverseAt {n : ℕ} (T : ℝ≥0) (i : Fin n) (p : SpatialPath n) :
    scalarPath i (spatialPathReverseAt T p)=realPathReverseAt T (scalarPath i p) := by
  ext t
  rfl

variable {W : Type*} [MeasurableSpace W] {P : Measure W} {B : ℝ≥0→W→ℝ}

def reverseProcess (T : ℝ≥0) (B : ℝ≥0→W→ℝ) (t : ℝ≥0) (w : W) : ℝ :=
  (B (T-t) w-B T w)+(B (max T t) w-B T w)

theorem reverseProcess_gaussian (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    IsGaussianProcess (reverseProcess T B) P := by
  apply hB.isGaussianProcess.of_isGaussianProcess
  intro t
  classical
  refine ⟨{T-t,T,max T t},?_,?_⟩
  · exact {
      toFun x := (x ⟨T-t,by simp⟩-x ⟨T,by simp⟩)+(x ⟨max T t,by simp⟩-x ⟨T,by simp⟩)
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring }
  · intro w
    rfl

theorem reverseProcess_preBrownian (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    IsPreBrownianReal (reverseProcess T B) P := by
  letI : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hMem (t : ℝ≥0) := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hInt (t : ℝ≥0) := hB.integrable_eval t
  refine (reverseProcess_gaussian hB T).isPreBrownianReal_of_covariance (fun t=>?_) (fun s t hst=>?_)
  · have hd (u : ℝ≥0) : (∫ x, B u x-B T x ∂P)=0 := by
      calc
        _ = (∫ x,B u x ∂P)-(∫ x,B T x ∂P) := integral_sub (hInt u) (hInt T)
        _ = 0 := by rw [hB.integral_eval,hB.integral_eval,sub_zero]
    calc
      _ = (∫ x,B (T-t) x-B T x ∂P)+(∫ x,B (max T t) x-B T x ∂P) :=
        integral_add ((hInt (T-t)).sub (hInt T)) ((hInt (max T t)).sub (hInt T))
      _ = 0 := by rw [hd,hd,add_zero]
  · let A (u : ℝ≥0) := B (T-u)-B T
    let C (u : ℝ≥0) := B (max T u)-B T
    have hA (u : ℝ≥0) : MemLp (A u) 2 P := (hMem _).sub (hMem _)
    have hC (u : ℝ≥0) : MemLp (C u) 2 P := (hMem _).sub (hMem _)
    change cov[A s+C s,A t+C t;P]=(s:ℝ)
    rw [covariance_add_left (hA s) (hC s) ((hA t).add (hC t)),
      covariance_add_right (hA s) (hA t) (hC t),
      covariance_add_right (hC s) (hA t) (hC t)]
    dsimp only [A,C]
    simp only [covariance_sub_sub (hMem _) (hMem _) (hMem _) (hMem _),
      hB.covariance_eval]
    by_cases ht : t≤T
    · have hs : s≤T := hst.trans ht
      have hRev : T-t≤T-s := tsub_le_tsub_left hst T
      simp only [max_eq_left hs,max_eq_left ht,
        min_eq_right hRev,min_eq_left (tsub_le_self : T-s≤T),
        min_eq_left (tsub_le_self : T-t≤T),min_eq_right (tsub_le_self : T-s≤T),
        min_eq_right (tsub_le_self : T-t≤T),min_self,NNReal.coe_sub hs,NNReal.coe_sub ht]
      ring
    · have ht' : T≤t := le_of_not_ge ht
      by_cases hs : s≤T
      · simp only [max_eq_left hs,max_eq_right ht',tsub_eq_zero_of_le ht',
          min_zero,zero_min,min_self,min_eq_left (tsub_le_self : T-s≤T),
          min_eq_right (tsub_le_self : T-s≤T),min_eq_left ht',min_eq_right ht',
          min_eq_left ((tsub_le_self : T-s≤T).trans ht'),min_eq_right ((tsub_le_self : T-s≤T).trans ht'),
          NNReal.coe_sub hs,NNReal.coe_zero]
        ring
      · have hs' : T≤s := le_of_not_ge hs
        simp only [max_eq_right hs',max_eq_right ht',tsub_eq_zero_of_le hs',tsub_eq_zero_of_le ht',
          min_zero,zero_min,min_self,min_eq_left hs',min_eq_right hs',min_eq_left ht',
          min_eq_right ht',min_eq_left hst,NNReal.coe_zero]
        ring

/-- The time-reversed segment with genuine later tail has the exact
canonical path law, not only a one-dimensional marginal identity. -/
theorem wienerLaw_reverseAt {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (T : ℝ≥0) : WienerLaw (Measure.map (spatialPathReverseAt T) P) := by
  letI := hP.probability
  have hm := spatialPathReverseAt_measurable (n:=n) T
  letI : IsProbabilityMeasure (Measure.map (spatialPathReverseAt T) P) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨inferInstance,?_,?_⟩
  · intro i
    have h := reverseProcess_preBrownian (hP.scalarBrownian i).toIsPreBrownianReal T
    constructor
    · constructor
      intro I
      let f (p : SpatialPath n) := I.restrict (fun t=>p t i)
      have hf : Measurable f := measurable_pi_iff.mpr (fun t=>by
        exact (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp
          (ContinuousMap.measurable_eval (t:ℝ≥0)))
      refine ⟨hf.aemeasurable,?_⟩
      change Measure.map f (Measure.map (spatialPathReverseAt T) P)=_
      rw [Measure.map_map hf hm]
      have he : f∘spatialPathReverseAt T=(fun p : SpatialPath n=>I.restrict
          (fun t=>reverseProcess T (fun u q=>q u i) t p)) := by
        funext p t
        rfl
      rw [he]
      exact (h.hasLaw I).map_eq
    · exact ae_of_all _ fun p=>(scalarPath i p).continuous
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n=>(scalarPath_measurable i).aemeasurable)).mpr
    have hcomp : (fun p : SpatialPath n=>fun i : Fin n=>scalarPath i p)∘spatialPathReverseAt T=
        (fun p i=>realPathReverseAt T (scalarPath i p)) := by
      funext p i
      exact scalarPath_reverseAt T i p
    rw [Measure.map_map (measurable_pi_iff.mpr scalarPath_measurable) hm,hcomp]
    have hI := hP.independent.comp (fun _=>realPathReverseAt T) (fun _=>realPathReverseAt_measurable T)
    change Measure.map (fun p i=>(realPathReverseAt T∘scalarPath i) p) P=_
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n=>
      ((realPathReverseAt_measurable T).comp (scalarPath_measurable i)).aemeasurable)).mp hI]
    congr 1
    funext i
    rw [Measure.map_map (scalarPath_measurable i) hm]
    congr 1

theorem actual_wiener_reverseAt {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) (T : ℝ≥0) : Measure.map (spatialPathReverseAt T) P=wienerMeasure n :=
  actual_wiener_unique (wienerLaw_reverseAt hP T)

end Caloric.Actual
