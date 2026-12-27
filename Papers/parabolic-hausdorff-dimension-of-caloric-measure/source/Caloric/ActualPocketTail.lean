import Caloric.ActualPocketTranslate

/-! Exact physical conditional split for interval endpoint law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def pocketFuturePoint (w : StopFrame 1) : SpaceTime 1 := (w.1.2,timeMake 0)
def pocketFuturePath (w : StopFrame 1) : SpaceTime 1×SpatialPath 1 := (pocketFuturePoint w,w.2)

def pocketFutureEvent (a b s : ℝ) (B : Set ℝ) : Set (StopFrame 1) :=
  {w | exitTime .forward (intervalDomain a b) (pocketFuturePoint w) w.2≠⊤ ∧
    exactIntervalEnd a b (pocketFuturePoint w) w.2=b ∧
      s+(exitTime .forward (intervalDomain a b) (pocketFuturePoint w) w.2).toReal∈B}

theorem pocketFutureEvent_measurable (a b s : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (pocketFutureEvent a b s B) := by
  have hP : Measurable pocketFuturePath :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
  have hτ := (actual_exitTime_joint_measurable (c:=.forward) (intervalDomain_open a b)).comp hP
  have hEnd := (intervalEnd_joint_measurable a b).comp hP
  exact (measurableSet_eq_fun hτ measurable_const).compl.inter
    ((measurableSet_eq_fun hEnd measurable_const).inter
      ((measurable_const.add (ENNReal.measurable_toReal.comp hτ)) hB))

/-- Actual endpoint law over B after time s; strict survival is
measurable in the past. Its full future is the exact independent
Wiener law. This receiver is the physical basis of the pocket density. -/
theorem intervalRight_after_split {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b)
    {s : ℝ≥0} (hs : 0<s) {B : Set ℝ} (hB : MeasurableSet B) (hsB : B⊆Ioi (s:ℝ)) :
    intervalRightTimeLaw a b z B≤
      ENNReal.ofReal ((b-a)^2/(8*(s:ℝ)))*(∫⁻ t in B,pocketRayEnvelope s t) := by
  let P := wienerMeasure 1
  let Ω := intervalDomain a b
  let E : Set (SpatialPath 1) := {p|exitTime .forward Ω z p≤(s:ℝ≥0∞)}ᶜ
  let A := (pastHitEvent .forward Ω z s)ᶜ
  have hEA : E=coordPast s ⁻¹' A := by
    rw [show E={p|exitTime .forward Ω z p≤(s:ℝ≥0∞)}ᶜ from rfl,
      finite_exit_event_past_preimage (intervalDomain_open a b) (intervalDomain_compl_nonempty a b)]
    rfl
  have hA := (pastHitEvent_measurable .forward Ω z s).compl
  have hE : MeasurableSet E := by rw [hEA];exact coordPast_measurable s hA
  let R := P.restrict E
  let F (p : SpatialPath 1) := actualFrame z.1 p s
  let V (p : SpatialPath 1) := actualState z.1 p s
  let ν := Measure.map V R
  let U := pocketFutureEvent a b s B
  have hU := pocketFutureEvent_measurable a b s hB
  have hF : Measurable F := (actualFrame_joint_continuous z.1).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hV : Measurable V := (actualState_joint_continuous z.1).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hLaw := deterministic_full_frame_law (wienerLaw_actual 1) z.1 s hA
  dsimp only at hLaw
  rw [←hEA] at hLaw
  change Measure.map F R=ν.prod P at hLaw
  let τ (p : SpatialPath 1) := exitTime .forward Ω z p
  let I : Set (SpatialPath 1) := {p|τ p≠⊤∧exactIntervalEnd a b z p=b}
  have hτ : Measurable τ := exitTime_measurable (intervalDomain_open a b) z
  have hI : MeasurableSet I := (measurableSet_eq_fun hτ measurable_const).compl.inter
    (measurableSet_eq_fun (exactIntervalEnd_measurable a b z) measurable_const)
  have hSet : ((fun p=>(τ p).toReal) ⁻¹' B)∩I⊆(F ⁻¹' U)∩E := by
    rintro p ⟨hpB,hpFin,hpEnd⟩
    have hpB' : (s:ℝ)<(τ p).toReal := hsB hpB
    have hslt : (s:ℝ≥0∞)<τ p := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hpFin).mp hpB'
    have hPE : p∈E := not_le.mpr hslt
    let w := trajectory .forward z p s
    let q := spatialPathShift s p
    let d := exitTime .forward Ω w q
    have hRestart : τ p=(s:ℝ≥0∞)+d :=
      exitTime_restart_eq (intervalDomain_open a b) z p s hslt.le
    have hdFin : d≠⊤ := by intro h;rw [hRestart,h,add_top] at hpFin;exact hpFin rfl
    have hDtime : exitTime .forward Ω (pocketFuturePoint (F p)) q=d :=
      intervalExitTime_time_invariant a b w 0 q
    have hElapsed : (τ p).toNNReal=s+d.toNNReal := by
      rw [hRestart,ENNReal.toNNReal_add ENNReal.coe_ne_top hdFin,ENNReal.toNNReal_coe]
    have hEnd : exactIntervalEnd a b (pocketFuturePoint (F p)) q=b := by
      rw [show pocketFuturePoint (F p)=(w.1,timeMake 0) from rfl,
        exactIntervalEnd_time_invariant]
      have hTraj := congrArg Prod.fst (actual_trajectory_restart .forward z p s d.toNNReal)
      have hEq := congrArg (fun x : Spatial 1=>x 0) hTraj
      change (physicalPos z.1 (s+d.toNNReal) p) 0=(physicalPos w.1 d.toNNReal q) 0 at hEq
      rw [←hElapsed] at hEq
      exact hEq.symm.trans hpEnd
    refine ⟨⟨?_,hEnd,?_⟩,hPE⟩
    · change exitTime .forward Ω (pocketFuturePoint (F p)) q≠⊤
      rw [hDtime];exact hdFin
    · change (s:ℝ)+(exitTime .forward Ω (pocketFuturePoint (F p)) q).toReal∈B
      rw [hDtime,←ENNReal.coe_toReal,←ENNReal.toReal_add ENNReal.coe_ne_top hdFin,←hRestart]
      exact hpB
  unfold intervalRightTimeLaw
  change Measure.map (fun p=>(τ p).toReal) (P.restrict I) B≤_
  have hτR : Measurable (fun p=>(τ p).toReal) := ENNReal.measurable_toReal.comp hτ
  rw [Measure.map_apply hτR hB,Measure.restrict_apply (hτR hB)]
  apply (measure_mono hSet).trans
  rw [←Measure.restrict_apply (hF hU),←Measure.map_apply hF hU,hLaw,
    Measure.prod_apply hU]
  have hInside : ∀ᵐ w ∂ν,pocketFuturePoint (w,0)∈Ω := by
    apply (ae_map_iff hV.aemeasurable ((measurable_snd.prodMk measurable_const)
      (intervalDomain_open a b).measurableSet)).2
    filter_upwards [ae_restrict_mem hE] with p hp
    have hIn : trajectory .forward z p s∈Ω := by
      by_contra hn
      exact hp ((exitTime_le_iff_hit (intervalDomain_open a b) z p s).2 ⟨_,le_rfl,hn⟩)
    exact hIn
  have hDom (w : StopState 1) (hw : pocketFuturePoint (w,0)∈Ω) :
      P (Prod.mk w ⁻¹' U)≤∫⁻ t in B,pocketRayEnvelope s t := by
    have h := intervalRight_translate_le hw (s:ℝ) hB hsB
    unfold intervalRightTimeLaw at h
    have hT : Measurable (fun p:SpatialPath 1=>(exitTime .forward Ω (pocketFuturePoint (w,0)) p).toReal) :=
      ENNReal.measurable_toReal.comp (exitTime_measurable (intervalDomain_open a b) (pocketFuturePoint (w,0)))
    have hB' : MeasurableSet ((fun t:ℝ=>(s:ℝ)+t) ⁻¹' B) :=
      (measurable_const.add measurable_id) hB
    rw [Measure.map_apply hT hB',Measure.restrict_apply (hT hB')] at h
    have he : Prod.mk w ⁻¹' U=
        ((fun p : SpatialPath 1=>(exitTime .forward Ω (pocketFuturePoint (w,0)) p).toReal) ⁻¹'
          ((fun t : ℝ=>(s:ℝ)+t) ⁻¹' B))∩
        {p|exitTime .forward Ω (pocketFuturePoint (w,0)) p≠⊤∧
          exactIntervalEnd a b (pocketFuturePoint (w,0)) p=b} := by
      ext p
      simp [U,pocketFutureEvent,pocketFuturePoint,Ω,and_assoc,and_comm,and_left_comm]
    rwa [he]
  apply (lintegral_mono_ae (hInside.mono hDom)).trans
  rw [lintegral_const,mul_comm]
  gcongr
  unfold ν
  rw [Measure.map_apply hV MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  rw [←ENNReal.ofReal_toReal (measure_ne_top P E)]
  apply ENNReal.ofReal_le_ofReal
  have hSub : E⊆{p|(s:ℝ≥0∞)≤exitTime .forward Ω z p} := by
    intro p hp
    change ¬exitTime .forward Ω z p≤(s:ℝ≥0∞) at hp
    change (s:ℝ≥0∞)≤exitTime .forward Ω z p
    exact le_of_lt (lt_of_not_ge hp)
  exact (measureReal_mono hSub).trans (actual_interval_survival hz hs)

end Caloric.Actual
