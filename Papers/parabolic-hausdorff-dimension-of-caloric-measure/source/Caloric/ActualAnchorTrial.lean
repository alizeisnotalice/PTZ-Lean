import Caloric.ActualAnchorGaussianCost

/-! Draft actual renewal/absorption defect inequality. Instead of
constructing countably many trials explicitly, take the supremum
of the true defect over starting times at the fixed anchor and
use one exact conditional restart. The resulting inequality
S <= cost + (1-epsilon)S is precisely the geometric trial bound,
and has no presumed renewal independence. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

theorem actual_anchor_one_trial {c : Clock} {Ω : Set (SpaceTime 1)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) (x : Spatial 1) {a : ℝ≥0} (ha : 0<a)
    {H : ℝ} (hH : 0<H) (T : ℝ)
    (hSuccess : (1/4096:ℝ≥0∞)≤wienerMeasure 1
      {p | exitTime c Ω (x,timeMake T) p≤(5:ℝ≥0∞)*(a:ℝ≥0∞)}) :
    actualExpectedDefect c Ω H (x,timeMake T)≤
      5*(a:ℝ)/H^2+4*√(a:ℝ)/H+(1-1/4096)*anchorDefectSup c Ω x H := by
  let P := wienerMeasure 1
  let z : SpaceTime 1 := (x,timeMake T)
  let s : ℝ≥0 := 5*a
  let S := anchorDefectSup c Ω x H
  let E : Set (SpatialPath 1) := {p|exitTime c Ω z p≤(s:ℝ≥0∞)}ᶜ
  let A := (pastHitEvent c Ω z s)ᶜ
  have hEA : E=coordPast s ⁻¹' A := by
    rw [show E={p|exitTime c Ω z p≤(s:ℝ≥0∞)}ᶜ from rfl,finite_exit_event_past_preimage hΩ hC]
    rfl
  have hA : MeasurableSet A := (pastHitEvent_measurable c Ω z s).compl
  have hE : MeasurableSet E := by rw [hEA];exact coordPast_measurable s hA
  let R := P.restrict E
  let F (p : SpatialPath 1) := actualFrame x p s
  let V (p : SpatialPath 1) := actualState x p s
  let ν := Measure.map V R
  let g := remainingDefect c Ω H T
  have hF : Measurable F := (actualFrame_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hV : Measurable V := (actualState_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hG := remainingDefect_measurable (c:=c) hΩ H T
  have hLaw := deterministic_full_frame_law (wienerLaw_actual 1) x s hA
  dsimp only at hLaw
  rw [←hEA] at hLaw
  change Measure.map F R=ν.prod P at hLaw
  have hInt : Integrable g (ν.prod P) := remainingDefect_integrable (c:=c) hΩ H T _
  have hCond : (∫ p in E,g (F p) ∂P)=∫ w,actualExpectedDefect c Ω H
      (restartTimeState c T w) ∂ν := by
    change (∫ p,g (F p) ∂R)=_
    rw [←integral_map hF.aemeasurable hG.aestronglyMeasurable,hLaw,integral_prod _ hInt]
    rfl
  have hνMass : ν.real univ≤1-1/4096 := by
    change (ν univ).toReal≤_
    rw [Measure.map_apply hV MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    have hS : MeasurableSet {p : SpatialPath 1|exitTime c Ω z p≤(s:ℝ≥0∞)} :=
      measurableSet_le (exitTime_measurable hΩ z) measurable_const
    have h1 : ((P {p|exitTime c Ω z p≤(s:ℝ≥0∞)}).toReal)≥1/4096 := by
      have hh : (1/4096:ℝ≥0∞)≤P {p|exitTime c Ω z p≤(s:ℝ≥0∞)} := by
        simpa [P,z,s] using hSuccess
      simpa using ENNReal.toReal_mono (measure_ne_top P _) hh
    unfold E
    change P.real {p|exitTime c Ω z p≤(s:ℝ≥0∞)}ᶜ≤_
    rw [measureReal_compl hS,probReal_univ]
    change P.real {p|exitTime c Ω z p≤(s:ℝ≥0∞)}≥1/4096 at h1
    linarith
  have hNonneg : 0≤S := (anchorDefectSup_mem_Icc (c:=c) hΩ x H).1
  let cost (w : StopState 1) : ℝ := |w.2 0-x 0|/H
  have hCost : Measurable cost := by
    unfold cost
    exact (continuous_abs.measurable.comp (((PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp measurable_snd).sub measurable_const)).div_const H
  have hIG : Integrable (fun p=>g (F p)) P := Integrable.of_bound
    (hG.comp hF).aestronglyMeasurable 1 (ae_of_all _ fun p=>by
      rw [Real.norm_of_nonneg (remainingDefect_mem_Icc c Ω H T _).1]
      exact (remainingDefect_mem_Icc c Ω H T _).2)
  have hCostP : Integrable (fun p=>cost (V p)) P :=
    (actual_displacement_integrable x s).div_const H
  have hCostν : Integrable cost ν :=
    (integrable_map_measure hCost.aestronglyMeasurable hV.aemeasurable).2 hCostP.integrableOn
  have hBounded : Integrable (fun w=>actualExpectedDefect c Ω H (restartTimeState c T w)) ν :=
    Integrable.of_bound ((actualExpectedDefect_measurable (c:=c) hΩ H).comp
      (restartTimeState_continuous c T).measurable).aestronglyMeasurable 1
      (ae_of_all _ fun w=>by rw [Real.norm_of_nonneg (actualExpectedDefect_mem_Icc (c:=c) hΩ H _).1]
                             exact (actualExpectedDefect_mem_Icc (c:=c) hΩ H _).2)
  have hCondUpper : (∫ p in E,g (F p) ∂P)≤4*√(a:ℝ)/H+(1-1/4096)*S := by
    rw [hCond]
    apply (integral_mono hBounded (hCostν.add (integrable_const S)) (fun w=>
      actual_defect_from_anchor_sup (c:=c) hΩ x hH (restartTimeState c T w))).trans
    change (∫w,cost w+S ∂ν)≤_
    rw [integral_add hCostν (integrable_const S),integral_const,smul_eq_mul]
    have hCν : (∫ w,cost w ∂ν)≤4*√(a:ℝ)/H := by
      unfold ν
      rw [integral_map hV.aemeasurable hCost.aestronglyMeasurable]
      apply (integral_mono_measure (Measure.restrict_le_self) (ae_of_all _ fun _=>div_nonneg (abs_nonneg _) hH.le)
        hCostP).trans
      change (∫ p,|(physicalPos x s p) 0-x 0|/H ∂P)≤_
      rw [MeasureTheory.integral_div]
      exact div_le_div_of_nonneg_right (actual_anchor_displacement_cost ha x) hH.le
    nlinarith [mul_le_mul_of_nonneg_right hνMass hNonneg]
  have hPath (p : SpatialPath 1) : laplaceDefect H (exitTime c Ω z p)≤
      laplaceDefect H (s:ℝ≥0∞)+E.indicator (fun p=>g (F p)) p := by
    by_cases hp:p∈E
    · rw [indicator_of_mem hp]
      apply (laplaceDefect_mono H (exitTime_restart_le (c:=c) hΩ z p s)).trans
      have h := laplaceDefect_subadd H (s:ℝ≥0∞)
        (exitTime c Ω (trajectory c z p s) (spatialPathShift s p))
      simpa [g,F,remainingDefect,actualFrame,←restart_actualState,z] using h
    · rw [indicator_of_notMem hp,add_zero]
      apply laplaceDefect_mono
      simpa [E] using hp
  have h := integral_mono (actualDefect_integrable (c:=c) hΩ H z)
    ((integrable_const _).add (hIG.indicator hE)) hPath
  change actualExpectedDefect c Ω H z≤∫ p,laplaceDefect H (s:ℝ≥0∞)+E.indicator (fun p=>g (F p)) p ∂P at h
  rw [integral_add (integrable_const _) (hIG.indicator hE),integral_const,probReal_univ,one_smul,integral_indicator hE] at h
  have hs : laplaceDefect H (s:ℝ≥0∞)≤5*(a:ℝ)/H^2 := by
    simpa [s] using laplaceDefect_le_elapsed H s
  exact h.trans (by simpa only [add_assoc] using add_le_add hs hCondUpper)

/-- At every starting time the success probability is uniform for
the actual target; solving the supremum inequality yields the literal
geometric-trial defect bound. -/
theorem actual_anchor_sup_defect {K : ℕ} (hK : 16≤K) (c : Clock)
    {a : ℝ≥0} (ha : 0<a) (u : ℕ→ℤ→ℝ) (x : Spatial 1)
    (hSep : ∀ k i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i)
    {H : ℝ} (hH : 0<H) :
    anchorDefectSup c (physicalAnchorTarget (2*K) a u x)ᶜ x H≤
      4096*(5*(a:ℝ)/H^2+4*√(a:ℝ)/H) := by
  let Ω := (physicalAnchorTarget (2*K) a u x)ᶜ
  have hΩ : IsOpen Ω := (physicalAnchorTarget_closed (2*K) a u x).isOpen_compl
  have hC : Ωᶜ.Nonempty := by
    have hs := actual_scaled_anchor_hit hK c 0 ha u x hSep
    by_contra! h
    have he : Ω=univ := by simpa using h
    have hh : {p : SpatialPath 1|exitTime c Ω (x,timeMake 0) p≤5*(a:ℝ≥0∞)}=∅ := by
      ext p
      simp [exitTime,hitTimes,he,ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top]
    change (1/4096:ℝ≥0∞)≤wienerMeasure 1 {p|exitTime c Ω (x,timeMake 0) p≤5*(a:ℝ≥0∞)} at hs
    rw [hh,measure_empty] at hs
    norm_num at hs
  let S := anchorDefectSup c Ω x H
  have h := csSup_le (range_nonempty (fun T : ℝ=>actualExpectedDefect c Ω H (x,timeMake T)))
    (show ∀ v∈range (fun T : ℝ=>actualExpectedDefect c Ω H (x,timeMake T)),
      v≤5*(a:ℝ)/H^2+4*√(a:ℝ)/H+(1-1/4096)*S from by
      rintro _ ⟨T,rfl⟩
      exact actual_anchor_one_trial hΩ hC x ha hH T (actual_scaled_anchor_hit hK c T ha u x hSep))
  change S≤5*(a:ℝ)/H^2+4*√(a:ℝ)/H+(1-1/4096)*S at h
  change S≤_
  linarith

end Caloric.Actual
