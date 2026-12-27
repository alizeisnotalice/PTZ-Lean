import Caloric.ActualLaplaceDefect

/-! Draft renewal inequality on the actual first-exit delay from
an arbitrary point. The supremum is over literal deterministic
starting times at the fixed anchor; no assumed recurrence of
the dynamic target. The actual strong Markov law at free return
is used to bound the conditional remaining defect. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def anchorDefectSup (c : Clock) (Ω : Set (SpaceTime 1)) (x : Spatial 1) (H : ℝ) : ℝ :=
  sSup (range (fun T : ℝ=>actualExpectedDefect c Ω H (x,timeMake T)))

theorem anchorDefectSup_mem_Icc {c : Clock} {Ω : Set (SpaceTime 1)}
    (hΩ : IsOpen Ω) (x : Spatial 1) (H : ℝ) :
    anchorDefectSup c Ω x H∈Icc (0:ℝ) 1 := by
  have hB : BddAbove (range (fun T : ℝ=>actualExpectedDefect c Ω H (x,timeMake T))) :=
    ⟨1,by rintro _ ⟨T,rfl⟩;exact (actualExpectedDefect_mem_Icc hΩ H _).2⟩
  exact ⟨(actualExpectedDefect_mem_Icc hΩ H (x,timeMake 0)).1.trans
    (le_csSup hB (mem_range_self 0)),csSup_le (range_nonempty _) (by
      rintro _ ⟨T,rfl⟩
      exact (actualExpectedDefect_mem_Icc hΩ H _).2)⟩

theorem anchorDefectSup_ge {c : Clock} {Ω : Set (SpaceTime 1)} (hΩ : IsOpen Ω)
    (x : Spatial 1) (H T : ℝ) :
    actualExpectedDefect c Ω H (x,timeMake T)≤anchorDefectSup c Ω x H := by
  apply le_csSup _ (mem_range_self T)
  exact ⟨1,by rintro _ ⟨T,rfl⟩;exact (actualExpectedDefect_mem_Icc hΩ H _).2⟩

def restartTimeState (c : Clock) (T : ℝ) (w : StopState 1) : SpaceTime 1 :=
  (w.2,timeMake (clockTime c T w.1))

theorem restartTimeState_continuous (c : Clock) (T : ℝ) :
    Continuous (restartTimeState c T) :=
  continuous_snd.prodMk (continuous_timeMake.comp ((continuous_clockTime c T).comp continuous_fst))

theorem restart_actualState (c : Clock) (z : SpaceTime 1) (p : SpatialPath 1) (s : ℝ≥0) :
    restartTimeState c (timeValue z.2) (actualState z.1 p s)=trajectory c z p s := rfl

def remainingDefect (c : Clock) (Ω : Set (SpaceTime 1)) (H T : ℝ) (w : StopFrame 1) : ℝ :=
  laplaceDefect H (exitTime c Ω (restartTimeState c T w.1) w.2)

theorem remainingDefect_measurable {c : Clock} {Ω : Set (SpaceTime 1)}
    (hΩ : IsOpen Ω) (H T : ℝ) : Measurable (remainingDefect c Ω H T) := by
  let e (w : StopFrame 1) : SpaceTime 1×SpatialPath 1 := (restartTimeState c T w.1,w.2)
  have he : Measurable e := ((restartTimeState_continuous c T).measurable.comp measurable_fst).prodMk measurable_snd
  let F (w : SpaceTime 1×SpatialPath 1) := exitTime c Ω w.1 w.2
  have hF : Measurable F := actual_exitTime_joint_measurable hΩ
  change Measurable ((laplaceDefect H)∘F∘e)
  exact (laplaceDefect_measurable H).comp (hF.comp he)

theorem remainingDefect_mem_Icc (c : Clock) (Ω : Set (SpaceTime 1))
    (H T : ℝ) (w : StopFrame 1) : remainingDefect c Ω H T w∈Icc (0:ℝ) 1 :=
  ⟨laplaceDefect_nonneg _ _,laplaceDefect_le_one _ _⟩

theorem remainingDefect_integrable {c : Clock} {Ω : Set (SpaceTime 1)}
    (hΩ : IsOpen Ω) (H T : ℝ) (μ : Measure (StopFrame 1)) [IsFiniteMeasure μ] :
    Integrable (remainingDefect c Ω H T) μ :=
  Integrable.of_bound (remainingDefect_measurable hΩ H T).aestronglyMeasurable 1
    (ae_of_all _ fun w=>by rw [Real.norm_of_nonneg (remainingDefect_mem_Icc c Ω H T w).1]
                           exact (remainingDefect_mem_Icc c Ω H T w).2)

/-- Genuine expected delay defect from any spatial point is controlled
by the exact free first-return cost plus the supremum over starting
times at the same anchor. Uses full continuous-path strong Markov. -/
theorem actual_defect_from_anchor_sup {c : Clock} {Ω : Set (SpaceTime 1)}
    (hΩ : IsOpen Ω) (x : Spatial 1) {H : ℝ} (hH : 0<H) (z : SpaceTime 1) :
    actualExpectedDefect c Ω H z≤|z.1 0-x 0|/H+anchorDefectSup c Ω x H := by
  by_cases hx:z.1=x
  · rw [hx,sub_self,abs_zero,zero_div,zero_add]
    have he : z=(x,timeMake (timeValue z.2)) := by ext <;> simp [hx]
    rw [he]
    exact anchorDefectSup_ge hΩ x H _
  let P := wienerMeasure 1
  let D := pointReturnDomain x
  let τ (p : SpatialPath 1) := pointReturnTime x z p
  let s (p : SpatialPath 1) := (τ p).toNNReal
  let V (p : SpatialPath 1) := actualState z.1 p (s p)
  let F (p : SpatialPath 1) := actualFrame z.1 p (s p)
  let ν := Measure.map V P
  let g := remainingDefect c Ω H (timeValue z.2)
  have hτ : Measurable τ := exitTime_measurable (pointReturnDomain_open x) z
  have hs := ENNReal.measurable_toNNReal.comp hτ
  have hV : Measurable V := (actualState_joint_continuous z.1).measurable.comp (measurable_id.prodMk hs)
  have hF : Measurable F := (actualFrame_joint_continuous z.1).measurable.comp (measurable_id.prodMk hs)
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have hfin : ∀ᵐ p ∂P,τ p≠⊤ := actual_point_return_finite x z
  have hR : P.restrict (finiteExitSet .forward D z)=P := Measure.restrict_eq_self_of_ae_mem hfin
  have hLaw := actual_stopped_full_frame_finite_law (c:=.forward) (wienerLaw_actual 1)
    (pointReturnDomain_open x) (pointReturnDomain_compl_nonempty x) (show z∈D from hx) z.1
  dsimp only at hLaw
  change Measure.map F (P.restrict (finiteExitSet .forward D z))=
    (Measure.map V (P.restrict (finiteExitSet .forward D z))).prod (wienerMeasure 1) at hLaw
  rw [hR] at hLaw
  have hG := remainingDefect_measurable (c:=c) hΩ H (timeValue z.2)
  have hInt : Integrable g (ν.prod (wienerMeasure 1)) := remainingDefect_integrable hΩ H _ _
  have hJ : (∫ p,g (F p) ∂P)=∫ w,actualExpectedDefect c Ω H
      (restartTimeState c (timeValue z.2) w) ∂ν := by
    rw [←integral_map hF.aemeasurable hG.aestronglyMeasurable,hLaw,integral_prod _ hInt]
    rfl
  have hAnchorAE : ∀ᵐ w ∂ν,w.2=x := by
    apply (ae_map_iff hV.aemeasurable (measurableSet_eq_fun measurable_snd measurable_const)).2
    filter_upwards [hfin] with p hp
    exact pointReturnTime_at_anchor .forward hp
  have hRemain : (∫ p,g (F p) ∂P)≤anchorDefectSup c Ω x H := by
    rw [hJ]
    have hm := ((actualExpectedDefect_measurable (c:=c) hΩ H).comp
      (restartTimeState_continuous c (timeValue z.2)).measurable)
    have hMem : ∀ w,actualExpectedDefect c Ω H
        (restartTimeState c (timeValue z.2) w)∈Icc (0:ℝ) 1 :=
      fun w=>actualExpectedDefect_mem_Icc hΩ H _
    have hI : Integrable (fun w=>actualExpectedDefect c Ω H
        (restartTimeState c (timeValue z.2) w)) ν :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun w=>by
        rw [Real.norm_of_nonneg (hMem w).1];exact (hMem w).2)
    have hA : ∀ᵐ w ∂ν,actualExpectedDefect c Ω H
        (restartTimeState c (timeValue z.2) w)≤anchorDefectSup c Ω x H := by
      filter_upwards [hAnchorAE] with w hw
      unfold restartTimeState
      rw [hw]
      exact anchorDefectSup_ge hΩ x H _
    simpa using integral_mono_ae hI (integrable_const _) hA
  have hPath : ∀ᵐ p ∂P,laplaceDefect H (exitTime c Ω z p)≤laplaceDefect H (τ p)+g (F p) := by
    filter_upwards [hfin] with p hp
    have h := laplaceDefect_mono H (exitTime_restart_le (c:=c) hΩ z p (s p))
    have hS := laplaceDefect_subadd H ((s p:ℝ≥0):ℝ≥0∞)
      (exitTime c Ω (trajectory c z p (s p)) (spatialPathShift (s p) p))
    exact h.trans (by
      have he : ((s p:ℝ≥0):ℝ≥0∞)=τ p := ENNReal.coe_toNNReal hp
      simpa [he,g,F,remainingDefect,actualFrame,restart_actualState] using hS)
  have hIR : Integrable (fun p=>laplaceDefect H (τ p)) P :=
    actualDefect_integrable (c:=.forward) (pointReturnDomain_open x) H z
  have hIF : Integrable (fun p=>g (F p)) P := Integrable.of_bound
    (hG.comp hF).aestronglyMeasurable 1 (ae_of_all _ fun p=>by
      rw [Real.norm_of_nonneg (remainingDefect_mem_Icc c Ω H _ _).1]
      exact (remainingDefect_mem_Icc c Ω H _ _).2)
  have h := integral_mono_ae (actualDefect_integrable (c:=c) hΩ H z) (hIR.add hIF) hPath
  change actualExpectedDefect c Ω H z≤∫ p,laplaceDefect H (τ p)+g (F p) ∂P at h
  rw [integral_add hIR hIF] at h
  exact h.trans (add_le_add (actual_point_return_defect_le x z hH) hRemain)

end Caloric.Actual
