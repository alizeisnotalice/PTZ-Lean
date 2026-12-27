import Caloric.ActualJointExit
import Caloric.ActualRayLaplaceLaw
import Caloric.ActualRayReturn

/-! Draft true return law from arbitrary spatial start to one anchor:
the genuine continuous first hit, exact recurrence and Laplace defect,
both signed displacements and both time directions. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

theorem spatialPath_neg_measurable {n : ℕ} :
    Measurable (fun p : SpatialPath n=>-p) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval t).neg

theorem realPath_neg_measurable : Measurable (fun p : RealPath=>-p) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval t).neg

theorem scalarPath_neg {n : ℕ} (i : Fin n) (p : SpatialPath n) :
    scalarPath i (-p)=-scalarPath i p := by
  ext t
  simp [scalarPath_apply]

theorem wienerLaw_neg {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P) :
    WienerLaw (Measure.map (fun p=>-p) P) := by
  letI := hP.probability
  have hm := spatialPath_neg_measurable (n:=n)
  letI : IsProbabilityMeasure (Measure.map (fun p=>-p) P) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨inferInstance,?_,?_⟩
  · intro i
    have hNeg := (hP.scalarBrownian i).neg
    constructor
    · constructor
      intro I
      let f (p : SpatialPath n) := I.restrict (fun t=>p t i)
      have hf : Measurable f := measurable_pi_iff.mpr (fun t=>by
        exact (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp
          (ContinuousMap.measurable_eval (t:ℝ≥0)))
      refine ⟨hf.aemeasurable,?_⟩
      change Measure.map f (Measure.map (fun p : SpatialPath n=>-p) P)=_
      rw [Measure.map_map hf hm]
      have he : f∘(fun p=>-p)=(fun p : SpatialPath n=>I.restrict (fun t=>-(p t i))) := by
        funext p t
        simp [f]
      rw [he]
      exact (hNeg.hasLaw I).map_eq
    · exact ae_of_all _ fun p=>(scalarPath i p).continuous
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n=>(scalarPath_measurable i).aemeasurable)).mpr
    have hcomp : (fun p : SpatialPath n=>fun i : Fin n=>scalarPath i p)∘(fun p=>-p)=
        (fun p i=>-scalarPath i p) := by
      funext p i
      exact scalarPath_neg i p
    rw [Measure.map_map (measurable_pi_iff.mpr scalarPath_measurable) hm,hcomp]
    have hI := hP.independent.comp (fun _ p=>-p) (fun _=>realPath_neg_measurable)
    change Measure.map (fun p i=>((fun q : RealPath=>-q)∘scalarPath i) p) P=_
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n=>
      (realPath_neg_measurable.comp (scalarPath_measurable i)).aemeasurable)).mp hI]
    congr 1
    funext i
    rw [Measure.map_map (scalarPath_measurable i) hm]
    congr 1

theorem actual_wiener_neg {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P) :
    Measure.map (fun p=>-p) P=wienerMeasure n := actual_wiener_unique (wienerLaw_neg hP)

def pointReturnDomain (x : Spatial 1) : Set (SpaceTime 1) := {z|z.1≠x}

theorem pointReturnDomain_open (x : Spatial 1) : IsOpen (pointReturnDomain x) :=
  isClosed_singleton.isOpen_compl.preimage continuous_fst

theorem pointReturnDomain_compl_nonempty (x : Spatial 1) :
    (pointReturnDomain x)ᶜ.Nonempty := ⟨(x,timeMake 0),by simp [pointReturnDomain]⟩

def pointReturnTime (x : Spatial 1) (z : SpaceTime 1) (p : SpatialPath 1) :=
  exitTime .forward (pointReturnDomain x) z p

theorem pointReturnTime_clock (c : Clock) (x : Spatial 1) (z : SpaceTime 1) (p : SpatialPath 1) :
    exitTime c (pointReturnDomain x) z p=pointReturnTime x z p := by
  have he : hitTimes c (pointReturnDomain x) z p=hitTimes .forward (pointReturnDomain x) z p := by
    ext t
    simp [hitTimes,trajectory,pointReturnDomain]
  unfold pointReturnTime exitTime
  rw [he]

theorem pointReturnTime_measurable (x : Spatial 1) :
    Measurable (fun w : SpaceTime 1×SpatialPath 1=>pointReturnTime x w.1 w.2) :=
  actual_exitTime_joint_measurable (pointReturnDomain_open x)

/-- True hit of a point in one dimension at the first exit of
the punctured line, regardless of the time direction. -/
theorem pointReturnTime_at_anchor (c : Clock) {x : Spatial 1} {z : SpaceTime 1}
    {p : SpatialPath 1} (hf : pointReturnTime x z p≠⊤) :
    (trajectory c z p (pointReturnTime x z p).toNNReal).1=x := by
  have h := (exitTime_isLeast (c:=c) (pointReturnDomain_open x) (z:=z) (p:=p) (by
    rw [pointReturnTime_clock];exact hf)).1
  rw [pointReturnTime_clock] at h
  simpa [hitTimes,pointReturnDomain] using h

theorem pointReturnTime_zero {x : Spatial 1} {z : SpaceTime 1} (hz : z.1=x)
    {p : SpatialPath 1} (hp : p 0=0) : pointReturnTime x z p=0 := by
  unfold pointReturnTime
  apply le_antisymm _ zero_le
  exact (exitTime_le_iff_hit (pointReturnDomain_open x) z p 0).2
    ⟨0,le_rfl,by rw [hitTimes,mem_setOf_eq,trajectory_zero _ _ _ hp];simp [pointReturnDomain,hz]⟩

theorem ray_to_point_return {x : Spatial 1} {z : SpaceTime 1} {p : SpatialPath 1}
    (hp : p 0=0) (hpos : z.1 0<x 0) :
    pointReturnTime x z p=exitTime .forward (rayDomain (0:Fin 1) (x 0-z.1 0)) (rayPole 1) p := by
  let b := x 0-z.1 0
  have hb : 0<b := sub_pos.2 hpos
  let R := exitTime .forward (rayDomain (0:Fin 1) b) (rayPole 1) p
  let S := pointReturnTime x z p
  have hRay (t : ℝ≥0) (ht : t∈hitTimes .forward (pointReturnDomain x) z p) :
      t∈hitTimes .forward (rayDomain (0:Fin 1) b) (rayPole 1) p := by
    have hh : (trajectory .forward z p t).1=x := by simpa [hitTimes,pointReturnDomain] using ht
    have hi := congrArg (fun y : Spatial 1=>y 0) hh
    simp [trajectory] at hi
    change ¬(trajectory .forward (rayPole 1) p t).1 0<b
    simp [trajectory,rayPole,b]
    linarith
  change S=R
  apply le_antisymm
  · by_cases h:R=⊤
    · rw [h];exact le_top
    · have hHit := ray_exit_coordinate (0:Fin 1) hb hp h
      have hh : R.toNNReal∈hitTimes .forward (pointReturnDomain x) z p := by
        change ¬(trajectory .forward z p R.toNNReal).1≠x
        push_neg
        ext i
        have hi : i=0 := Subsingleton.elim _ _
        subst i
        change z.1 0+√(2:ℝ)*p R.toNNReal 0=x 0
        simp [physicalPos] at hHit
        unfold b at hHit
        linarith
      have hle := (exitTime_le_iff_hit (pointReturnDomain_open x) z p R.toNNReal).2 ⟨_,le_rfl,hh⟩
      change exitTime .forward (pointReturnDomain x) z p≤R
      rw [ENNReal.coe_toNNReal h] at hle
      exact hle
  · by_cases h:S=⊤
    · rw [h];exact le_top
    · have hh := (exitTime_isLeast (pointReturnDomain_open x) h).1
      have hle := (exitTime_le_iff_hit (rayDomain_open (0:Fin 1) b) (rayPole 1) p S.toNNReal).2
        ⟨_,le_rfl,hRay _ hh⟩
      simpa [ENNReal.coe_toNNReal h] using hle

/-- Translation and reflection of the punctured-line target are
pathwise exact; the real coordinates both change sign. -/
theorem pointReturnTime_reflect (x : Spatial 1) (z : SpaceTime 1) (p : SpatialPath 1) :
    pointReturnTime (-x) (-z.1,z.2) (-p)=pointReturnTime x z p := by
  have he : hitTimes .forward (pointReturnDomain (-x)) (-z.1,z.2) (-p)=
      hitTimes .forward (pointReturnDomain x) z p := by
    ext t
    change ¬(-z.1+√(2:ℝ) • (-p) t)≠-x ↔ ¬(z.1+√(2:ℝ) • p t)≠x
    have hs : -z.1+√(2:ℝ) • (-p) t=-(z.1+√(2:ℝ) • p t) := by
      simp only [ContinuousMap.neg_apply,smul_neg]
      abel
    rw [hs]
    simp only [not_not,neg_inj]
  unfold pointReturnTime exitTime
  rw [he]

theorem actual_point_return_finite (x : Spatial 1) (z : SpaceTime 1) :
    ∀ᵐ p ∂wienerMeasure 1,pointReturnTime x z p≠⊤ := by
  rcases lt_trichotomy (z.1 0) (x 0) with hl|he|hr
  · filter_upwards [wiener_zero_ae (wienerLaw_actual 1),actual_ray_hit_finite_ae
      (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 hl)] with p hp hfin
    rwa [ray_to_point_return hp hl]
  · have hz : z.1=x := by ext i;have h : i=0 := Subsingleton.elim _ _;simpa [h] using he
    filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
    rw [pointReturnTime_zero hz hp]
    exact ENNReal.zero_ne_top
  · have hpos : (-z.1:Spatial 1) 0<(-x:Spatial 1) 0 := by simpa using neg_lt_neg hr
    have h1 : ∀ᵐ p ∂wienerMeasure 1,pointReturnTime (-x) (-z.1,z.2) p≠⊤ := by
      filter_upwards [wiener_zero_ae (wienerLaw_actual 1),actual_ray_hit_finite_ae
        (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 hpos)] with p hp hfin
      rwa [ray_to_point_return hp hpos]
    rw [←actual_wiener_neg (wienerLaw_actual 1),ae_map_iff spatialPath_neg_measurable.aemeasurable] at h1
    · filter_upwards [h1] with p hp
      rwa [pointReturnTime_reflect] at hp
    · exact (measurableSet_eq_fun (exitTime_measurable (pointReturnDomain_open (-x)) _) measurable_const).compl

end Caloric.Actual
