import Caloric.ActualKilledTransition

/-! Actual Markov composition of strict-survival transition actions.
The middle is later replaced by the real free heat law. This proof
uses actual past and full continuous future, not an assumed
Chapman-Kolmogorov law for killed densities. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

def killedAction {n:ℕ} (c:Clock) (Ω:Set (SpaceTime n))
    (s:ℝ) (t:ℝ≥0) (f:Spatial n→ℝ≥0∞) (x:Spatial n) : ℝ≥0∞ :=
  ∫⁻ p,strictSurvivalWeight c Ω s t (x,p)*f (physicalPos x t p) ∂wienerMeasure n

theorem killedAction_measurable {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω)
    (s:ℝ) (t:ℝ≥0) {f:Spatial n→ℝ≥0∞} (hf:Measurable f) :
    Measurable (killedAction c Ω s t f) := by
  let F (w : Spatial n×SpatialPath n) := strictSurvivalWeight c Ω s t w*
    f (physicalPos w.1 t w.2)
  have hF : Measurable F := (strictSurvivalWeight_measurable hΩ c s t).mul
    (hf.comp (reverseInitial_measurable (n:=n) t).fst)
  change Measurable (fun x=>∫⁻p,F (x,p) ∂wienerMeasure n)
  exact hF.lintegral_prod_right'

theorem killedAction_law {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω)
    (s:ℝ) (t:ℝ≥0) {f:Spatial n→ℝ≥0∞} (hf:Measurable f) (x:Spatial n) :
    killedAction c Ω s t f x=∫⁻ y,f y ∂killedPositionLaw c Ω ((x,timeMake s),t) := by
  let S := {p:SpatialPath n|(t:ℝ≥0∞)<exitTime c Ω (x,timeMake s) p}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (exitTime_measurable hΩ _)
  unfold killedPositionLaw
  rw [lintegral_map hf (physicalPos_variable_measurable x measurable_const)]
  change _=∫⁻ p in S,f (physicalPos x t p) ∂wienerMeasure n
  rw [←lintegral_indicator hS]
  unfold killedAction
  apply lintegral_congr
  intro p
  by_cases hp:p∈S
  · simp only [indicator_of_mem hp]
    change (if p∈S then (1:ℝ≥0∞) else 0)*_=_
    simp [hp]
  · simp only [indicator_of_notMem hp]
    change (if p∈S then (1:ℝ≥0∞) else 0)*_=_
    simp [hp]

lemma strictSurvival_past_set {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty) (z:SpaceTime n) (u:ℝ≥0) :
    {p:SpatialPath n|(u:ℝ≥0∞)<exitTime c Ω z p}=coordPast u ⁻¹' (pastHitEvent c Ω z u)ᶜ := by
  have h := congrArg (fun S:Set (SpatialPath n)=>Sᶜ) (finite_exit_event_past_preimage (c:=c) hΩ hC z u)
  simpa only [compl_setOf,not_le,preimage_compl] using h

lemma strictSurvival_split {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω)
    (s:ℝ) (u v:ℝ≥0) (x:Spatial n) (p:SpatialPath n) :
    ((u+v:ℝ≥0):ℝ≥0∞)<exitTime c Ω (x,timeMake s) p ↔
      (u:ℝ≥0∞)<exitTime c Ω (x,timeMake s) p ∧
      (v:ℝ≥0∞)<exitTime c Ω (physicalPos x u p,timeMake (clockTime c s u))
        (spatialPathShift u p) := by
  rw [strictSurvives_iff hΩ,strictSurvives_iff hΩ,strictSurvives_iff hΩ]
  have hz : (physicalPos x u p,timeMake (clockTime c s u))=
      trajectory c (x,timeMake s) p u := rfl
  rw [hz]
  constructor
  · intro h
    refine ⟨fun a ha=>h a (ha.trans le_self_add),?_⟩
    intro b hb
    rw [←actual_trajectory_restart c (x,timeMake s) p u b]
    exact h _ (add_le_add_right hb _)
  · rintro ⟨h1,h2⟩ a ha
    by_cases h:a≤u
    · exact h1 a h
    · have hu : u≤a := le_of_not_ge h
      have hv : a-u≤v := by
        exact tsub_le_iff_right.mpr (by simpa [add_comm] using ha)
      have hh := h2 (a-u) hv
      rw [←actual_trajectory_restart c (x,timeMake s) p u (a-u),add_tsub_cancel_of_le hu] at hh
      exact hh

/-- Actual killed semigroup along the chronological physical clock. -/
theorem actual_killedAction_compose {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω) (hC:Ωᶜ.Nonempty) (s:ℝ) (u v:ℝ≥0)
    {f:Spatial n→ℝ≥0∞} (hf:Measurable f) (x:Spatial n) :
    killedAction c Ω s (u+v) f x=
      killedAction c Ω s u (killedAction c Ω (clockTime c s u) v f) x := by
  let P := wienerMeasure n
  let z : SpaceTime n := (x,timeMake s)
  let S : Set (SpatialPath n) := {p | (u:ℝ≥0∞)<exitTime c Ω z p}
  let A := (pastHitEvent c Ω z u)ᶜ
  let R := P.restrict S
  let state (p:SpatialPath n) := actualState x p u
  let frame (p:SpatialPath n) := actualFrame x p u
  let H := killedAction c Ω (clockTime c s u) v f
  let F (w:StopFrame n) := strictSurvivalWeight c Ω (clockTime c s u) v (w.1.2,w.2)*
    f (physicalPos w.1.2 v w.2)
  have hA : MeasurableSet A := (pastHitEvent_measurable c Ω z u).compl
  have hS : MeasurableSet S := measurableSet_lt measurable_const (exitTime_measurable hΩ z)
  have hH : Measurable H := killedAction_measurable c hΩ _ _ hf
  have hState : Measurable state := (actualState_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hFrame : Measurable frame := (actualFrame_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hF : Measurable F := ((strictSurvivalWeight_measurable hΩ c _ _).comp
    (measurable_fst.snd.prodMk measurable_snd)).mul
    ((hf.comp (reverseInitial_measurable (n:=n) v).fst).comp (measurable_fst.snd.prodMk measurable_snd))
  have hR : S=coordPast u ⁻¹' A := strictSurvival_past_set c hΩ hC z u
  have hMark : Measure.map frame R=(Measure.map state R).prod P := by
    unfold R P
    rw [hR]
    exact deterministic_full_frame_law (wienerLaw_actual n) x u hA
  have h1 : killedAction c Ω s (u+v) f x=∫⁻p,F (frame p) ∂R := by
    unfold R killedAction
    rw [←lintegral_indicator hS]
    apply lintegral_congr
    intro p
    have hs := strictSurvival_split c hΩ s u v x p
    have he : physicalPos x (u+v) p=physicalPos (physicalPos x u p) v (spatialPathShift u p) := by
      exact congrArg Prod.fst (actual_trajectory_restart c z p u v)
    by_cases h:p∈S
    · rw [indicator_of_mem h]
      unfold F frame actualFrame actualState strictSurvivalWeight
      change (u:ℝ≥0∞)<exitTime c Ω (x,timeMake s) p at h
      rw [←he]
      by_cases h2:(v:ℝ≥0∞)<exitTime c Ω (physicalPos x u p,timeMake (clockTime c s u)) (spatialPathShift u p)
      · rw [if_pos (hs.mpr ⟨h,h2⟩),if_pos h2]
      · rw [if_neg (fun hh=>h2 (hs.mp hh).2),if_neg h2]
    · rw [indicator_of_notMem h]
      unfold strictSurvivalWeight
      change ¬((u:ℝ≥0∞)<exitTime c Ω (x,timeMake s) p) at h
      rw [if_neg (fun hh=>h (hs.mp hh).1),zero_mul]
  rw [h1,←lintegral_map hF hFrame,hMark,lintegral_prod _ hF.aemeasurable]
  have he (w:StopState n) : (∫⁻p,F (w,p) ∂P)=H w.2 := rfl
  simp_rw [he]
  change (∫⁻w,(H∘Prod.snd) w ∂Measure.map state R)=_
  rw [lintegral_map (hH.comp measurable_snd) hState]
  unfold killedAction R
  rw [←lintegral_indicator hS]
  apply lintegral_congr
  intro p
  by_cases h:p∈S
  · rw [indicator_of_mem h]
    change _=(if p∈S then (1:ℝ≥0∞) else 0)*H (physicalPos x u p)
    simp [h,state,actualState]
  · rw [indicator_of_notMem h]
    change _=(if p∈S then (1:ℝ≥0∞) else 0)*H (physicalPos x u p)
    simp [h]

theorem killedAction_free_bound {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω)
    (s:ℝ) {t:ℝ≥0} (ht:0<t) {f:Spatial n→ℝ≥0∞} (hf:Measurable f) (x:Spatial n) :
    killedAction c Ω s t f x≤∫⁻ y,heatWeight (y-x) (t:ℝ)*f y := by
  rw [killedAction_law c hΩ s t hf x]
  apply (lintegral_mono' (killedPositionLaw_le_free c ((x,timeMake s),t) ht) le_rfl).trans_eq
  exact lintegral_withDensity_eq_lintegral_mul _
    (ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
      ((measurable_id.sub measurable_const).prodMk measurable_const))) hf

theorem killedAction_mono {n:ℕ} (c:Clock) (Ω:Set (SpaceTime n))
    (s:ℝ) (t:ℝ≥0) {f g:Spatial n→ℝ≥0∞} (h:∀x,f x≤g x) (x:Spatial n) :
    killedAction c Ω s t f x≤killedAction c Ω s t g x := by
  unfold killedAction
  exact lintegral_mono fun p=>mul_le_mul_right (h _) _

theorem killedAction_const {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω)
    (s:ℝ) (t:ℝ≥0) (K:ℝ≥0∞) (x:Spatial n) :
    killedAction c Ω s t (fun _=>K) x=K*killedAction c Ω s t (fun _=>1) x := by
  unfold killedAction
  simp only [mul_one]
  exact (lintegral_mul_const K ((strictSurvivalWeight_measurable hΩ c s t).comp (measurable_const.prodMk measurable_id))).trans (mul_comm _ _)

end Caloric.Actual
