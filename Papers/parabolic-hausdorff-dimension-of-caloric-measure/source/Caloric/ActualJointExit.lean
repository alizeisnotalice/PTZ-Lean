import Caloric.ActualFullFiniteFrame
import Caloric.ActualAnchorScale

/-! Draft joint Borel first-exit dependence on the start and the
continuous path, and the exact deterministic frame product law.
These are needed to evaluate the actual delay at a random new pole. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

theorem clockTime_joint_continuous (c : Clock) :
    Continuous (fun w : ℝ×ℝ≥0=>clockTime c w.1 w.2) := by
  cases c <;> unfold clockTime <;> fun_prop

theorem actual_trajectory_all_continuous {n : ℕ} (c : Clock) :
    Continuous (fun w : (SpaceTime n×SpatialPath n)×ℝ≥0=>
      trajectory c w.1.1 w.1.2 w.2) := by
  unfold trajectory
  have hE : Continuous (fun w : (SpaceTime n×SpatialPath n)×ℝ≥0=>w.1.2 w.2) :=
    continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)
  refine (continuous_fst.fst.fst.add (hE.const_smul (√(2:ℝ)))).prodMk ?_
  exact continuous_timeMake.comp ((clockTime_joint_continuous c).comp
    ((continuous_timeValue.comp continuous_fst.fst.snd).prodMk continuous_snd))

theorem joint_closed_hit_by {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (R : ℝ≥0) :
    IsClosed {w : SpaceTime n×SpatialPath n | ∃ u≤R,u∈hitTimes c Ω w.1 w.2} := by
  let I : Set ℝ≥0 := Icc 0 R
  letI : CompactSpace I := isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
  let F (w : (SpaceTime n×SpatialPath n)×I) : SpaceTime n := trajectory c w.1.1 w.1.2 w.2.val
  have hF : Continuous F := (actual_trajectory_all_continuous c).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let A := F ⁻¹' Ωᶜ
  have hA : IsClosed A := hΩ.isClosed_compl.preimage hF
  have he : {w : SpaceTime n×SpatialPath n | ∃ u≤R,u∈hitTimes c Ω w.1 w.2}=Prod.fst '' A := by
    ext p
    constructor
    · rintro ⟨u,hu,hout⟩
      exact ⟨(p,⟨u,zero_le,hu⟩),hout,rfl⟩
    · rintro ⟨⟨q,u⟩,hout,rfl⟩
      exact ⟨u.val,u.property.2,hout⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hA

theorem actual_exitTime_joint_measurable {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) :
    Measurable (fun w : SpaceTime n×SpatialPath n=>exitTime c Ω w.1 w.2) := by
  apply measurable_of_Iic
  intro T
  by_cases hT : T=⊤
  · rw [hT,Iic_top,preimage_univ]
    exact MeasurableSet.univ
  · have he : (fun w : SpaceTime n×SpatialPath n=>exitTime c Ω w.1 w.2) ⁻¹' Iic T=
        {w : SpaceTime n×SpatialPath n | ∃ u≤T.toNNReal,u∈hitTimes c Ω w.1 w.2} := by
      ext w
      rw [←ENNReal.coe_toNNReal hT]
      exact exitTime_le_iff_hit hΩ w.1 w.2 T.toNNReal
    rw [he]
    exact (joint_closed_hit_by hΩ T.toNNReal).measurableSet

/-- Actual joint law for all measurable stopped state/future events
after any deterministic time, restricted to any measurable past
event. Strong enough to integrate the first-exit delay of a random
new starting point, not only continuous tests. -/
theorem deterministic_full_frame_law {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) (x : Spatial n) (s : ℝ≥0)
    {A : Set (CoordinatePast n s)} (hA : MeasurableSet A) :
    let R := P.restrict (coordPast s ⁻¹' A)
    Measure.map (fun p=>actualFrame x p s) R=
      (Measure.map (fun p=>actualState x p s) R).prod (wienerMeasure n) := by
  letI := hP.probability
  dsimp only
  let R := P.restrict (coordPast s ⁻¹' A)
  let F (p : SpatialPath n) := actualFrame x p s
  let V (p : SpatialPath n) := actualState x p s
  have hF : Measurable F := (actualFrame_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hV : Measurable V := (actualState_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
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
  exact deterministic_full_markov hP x s φ hA

theorem clockTime_add (c : Clock) (T : ℝ) (s t : ℝ≥0) :
    clockTime c T (s+t)=clockTime c (clockTime c T s) t := by
  cases c <;> simp [clockTime,NNReal.coe_add] <;> ring

theorem actual_trajectory_restart {n : ℕ} (c : Clock) (z : SpaceTime n)
    (p : SpatialPath n) (s t : ℝ≥0) :
    trajectory c z p (s+t)=trajectory c (trajectory c z p s) (spatialPathShift s p) t := by
  apply Prod.ext
  · simp only [trajectory,spatialPathShift,ContinuousMap.coe_mk]
    rw [smul_sub]
    abel
  · simp [trajectory,clockTime_add]

/-- Actual first exit is dominated by a deterministic or path-dependent
waiting time plus the subsequent first exit. This is a pathwise
statement, even when the original first exit happened before waiting. -/
theorem exitTime_restart_le {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) (p : SpatialPath n) (s : ℝ≥0) :
    exitTime c Ω z p≤(s:ℝ≥0∞)+exitTime c Ω (trajectory c z p s) (spatialPathShift s p) := by
  let v := exitTime c Ω (trajectory c z p s) (spatialPathShift s p)
  by_cases h:v=⊤
  · simp [v] at h
    rw [h,add_top]
    exact le_top
  · have hh := (exitTime_isLeast hΩ h).1
    have hHit : s+v.toNNReal∈hitTimes c Ω z p := by
      change trajectory c z p (s+v.toNNReal)∉Ω
      rw [actual_trajectory_restart]
      exact hh
    have hb := (exitTime_le_iff_hit hΩ z p (s+v.toNNReal)).2 ⟨_,le_rfl,hHit⟩
    simpa [ENNReal.coe_toNNReal h] using hb

/-- Pathwise equality after waiting no longer than the first actual
exit. The result includes a hit exactly at the splitting time and
an infinite exit, so no survival-boundary event is smuggled in. -/
theorem exitTime_restart_eq {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (z : SpaceTime n) (p : SpatialPath n) (s : ℝ≥0)
    (hs : (s:ℝ≥0∞)≤exitTime c Ω z p) :
    exitTime c Ω z p=(s:ℝ≥0∞)+exitTime c Ω (trajectory c z p s) (spatialPathShift s p) := by
  apply le_antisymm (exitTime_restart_le hΩ z p s)
  by_cases h:exitTime c Ω z p=⊤
  · rw [h]
    exact le_top
  · let T := (exitTime c Ω z p).toNNReal
    have hT : (T:ℝ≥0∞)=exitTime c Ω z p := ENNReal.coe_toNNReal h
    have hsT : s≤T := by exact_mod_cast (show (s:ℝ≥0∞)≤T from hT.symm ▸ hs)
    have hst : s+(T-s)=T := add_tsub_cancel_of_le hsT
    have hHit : T-s∈hitTimes c Ω (trajectory c z p s) (spatialPathShift s p) := by
      change trajectory c (trajectory c z p s) (spatialPathShift s p) (T-s)∉Ω
      rw [←actual_trajectory_restart,hst]
      exact (exitTime_isLeast hΩ h).1
    have hh := (exitTime_le_iff_hit hΩ (trajectory c z p s) (spatialPathShift s p) (T-s)).2
      ⟨_,le_rfl,hHit⟩
    exact (add_le_add (le_refl (s:ℝ≥0∞)) hh).trans (by
      rw [←ENNReal.coe_add,hst,hT])

end Caloric.Actual
