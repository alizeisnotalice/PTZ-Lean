import Caloric.ActualPocketClipped

/-! True exit of a Brownian trajectory from the complement of two
spatial points. Both exterior half-lines and the bounded pocket
are exact components, with the same physical stopping time. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def staticPairDomain (a b : ℝ) : Set (SpaceTime 1) :=
  {z|z.1 0≠a∧z.1 0≠b}

theorem staticPairDomain_open (a b : ℝ) : IsOpen (staticPairDomain a b) := by
  let F : SpaceTime 1→ℝ := fun z=>z.1 0
  have hF : Continuous F := (PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).comp continuous_fst
  exact (isClosed_singleton.isOpen_compl.preimage hF).inter (isClosed_singleton.isOpen_compl.preimage hF)

def staticPairTime (a b:ℝ) (z:SpaceTime 1) (p:SpatialPath 1) : ℝ≥0∞ :=
  exitTime .forward (staticPairDomain a b) z p

def staticPairEnd (a b:ℝ) (z:SpaceTime 1) (p:SpatialPath 1) : ℝ :=
  (physicalPos z.1 (staticPairTime a b z p).toNNReal p) 0

theorem staticPairTime_joint_measurable (a b:ℝ) :
    Measurable (fun w:SpaceTime 1×SpatialPath 1=>staticPairTime a b w.1 w.2) :=
  actual_exitTime_joint_measurable (c:=.forward) (staticPairDomain_open a b)

theorem staticPairEnd_joint_measurable (a b:ℝ) :
    Measurable (fun w:SpaceTime 1×SpatialPath 1=>staticPairEnd a b w.1 w.2) := by
  have hτ := ENNReal.measurable_toNNReal.comp (staticPairTime_joint_measurable a b)
  have h := (actual_trajectory_all_continuous .forward).measurable.comp (measurable_id.prodMk hτ)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp measurable_fst).comp h

theorem staticPairTime_finite (a b:ℝ) (z:SpaceTime 1) :
    ∀ᵐ p ∂wienerMeasure 1,staticPairTime a b z p≠⊤ := by
  let x : Spatial 1 := WithLp.toLp 2 (fun _=>a)
  filter_upwards [actual_point_return_finite x z] with p hp
  have hle : staticPairTime a b z p≤pointReturnTime x z p :=
    actual_exitTime_domain_mono (staticPairDomain_open a b) (pointReturnDomain_open x)
      (fun w hw he=>by
        have hh := congrArg (fun v:Spatial 1=>v 0) he
        change w.1 0=a at hh
        exact hw.1 hh) z p
  exact ne_of_lt (hle.trans_lt (lt_top_iff_ne_top.2 hp))

theorem staticPairEnd_at_point {a b:ℝ} {z:SpaceTime 1} {p:SpatialPath 1}
    (hp:staticPairTime a b z p≠⊤) :
    staticPairEnd a b z p=a∨staticPairEnd a b z p=b := by
  have h := (exitTime_isLeast (staticPairDomain_open a b) hp).1
  change ¬((trajectory .forward z p (staticPairTime a b z p).toNNReal).1 0≠a∧
    (trajectory .forward z p (staticPairTime a b z p).toNNReal).1 0≠b) at h
  simpa only [not_and_or,not_not,trajectory,staticPairEnd,physicalPos] using h

theorem staticPairTime_inside {a b:ℝ} {z:SpaceTime 1} (hz:z∈intervalDomain a b) :
    ∀ᵐ p ∂wienerMeasure 1,
      staticPairTime a b z p=exitTime .forward (intervalDomain a b) z p ∧
      staticPairEnd a b z p=exactIntervalEnd a b z p := by
  filter_upwards [actual_interval_exit_finite hz,actual_interval_end_ae hz] with p hp hEnd
  let T := exitTime .forward (intervalDomain a b) z p
  have hL : T≤staticPairTime a b z p :=
    actual_exitTime_domain_mono (intervalDomain_open a b) (staticPairDomain_open a b)
      (fun w hw=>⟨hw.1.ne',hw.2.ne⟩) z p
  have hHit : T.toNNReal∈hitTimes .forward (staticPairDomain a b) z p := by
    change ¬(exactIntervalEnd a b z p≠a∧exactIntervalEnd a b z p≠b)
    rcases hEnd with h|h <;> simp [h]
  have hU := (exitTime_le_iff_hit (staticPairDomain_open a b) z p T.toNNReal).2 ⟨_,le_rfl,hHit⟩
  rw [ENNReal.coe_toNNReal hp] at hU
  have he : staticPairTime a b z p=T := le_antisymm hU hL
  exact ⟨he,by unfold staticPairEnd exactIntervalEnd;rw [he]⟩

def exteriorLeftDomain (a:ℝ) : Set (SpaceTime 1) := {z|z.1 0<a}
theorem exteriorLeftDomain_open (a:ℝ) : IsOpen (exteriorLeftDomain a) :=
  isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).comp continuous_fst) continuous_const

theorem exteriorLeftTime_eq_ray (a:ℝ) (z:SpaceTime 1) (p:SpatialPath 1) :
    exitTime .forward (exteriorLeftDomain a) z p=
      exitTime .forward (rayDomain (0:Fin 1) (a-z.1 0)) (rayPole 1) p := by
  have he : hitTimes .forward (exteriorLeftDomain a) z p=
      hitTimes .forward (rayDomain (0:Fin 1) (a-z.1 0)) (rayPole 1) p := by
    ext t
    change ¬((trajectory .forward z p t).1 0<a)↔
      ¬((trajectory .forward (rayPole 1) p t).1 0<a-z.1 0)
    simp [trajectory,rayPole] <;> constructor <;> intro h <;> linarith
  unfold exitTime
  rw [he]

theorem staticPairTime_left_exterior {a b:ℝ} (hab:a<b) {z:SpaceTime 1}
    (hz:z.1 0<a) :
    ∀ᵐ p ∂wienerMeasure 1,
      staticPairTime a b z p=
        exitTime .forward (rayDomain (0:Fin 1) (a-z.1 0)) (rayPole 1) p ∧
        staticPairEnd a b z p=a := by
  have hD := sub_pos.2 hz
  filter_upwards [wiener_zero_ae (wienerLaw_actual 1),
    actual_ray_hit_finite_ae (wienerLaw_actual 1) (0:Fin 1) hD] with p hp hR
  let T := exitTime .forward (rayDomain (0:Fin 1) (a-z.1 0)) (rayPole 1) p
  have hL := actual_exitTime_domain_mono (c:=.forward) (exteriorLeftDomain_open a)
    (staticPairDomain_open a b) (fun w hw=>⟨hw.ne, (hw.trans hab).ne⟩) z p
  rw [exteriorLeftTime_eq_ray] at hL
  have hA := ray_exit_coordinate (0:Fin 1) hD hp hR
  have hPos : (physicalPos z.1 T.toNNReal p) 0=a := by
    change (physicalPos (rayPole 1).1 T.toNNReal p) 0=a-z.1 0 at hA
    simp [physicalPos,rayPole] at hA ⊢
    linarith
  have hHit : T.toNNReal∈hitTimes .forward (staticPairDomain a b) z p := by
    change ¬((physicalPos z.1 T.toNNReal p) 0≠a∧(physicalPos z.1 T.toNNReal p) 0≠b)
    simp [hPos]
  have hU := (exitTime_le_iff_hit (staticPairDomain_open a b) z p T.toNNReal).2 ⟨_,le_rfl,hHit⟩
  rw [ENNReal.coe_toNNReal hR] at hU
  have he : staticPairTime a b z p=T := le_antisymm hU hL
  exact ⟨he,by unfold staticPairEnd;rw [he,hPos]⟩

theorem staticPairTime_reflect (a b:ℝ) (z:SpaceTime 1) (p:SpatialPath 1) :
    staticPairTime (-b) (-a) (-z.1,z.2) (-p)=staticPairTime a b z p := by
  have he : hitTimes .forward (staticPairDomain (-b) (-a)) (-z.1,z.2) (-p)=
      hitTimes .forward (staticPairDomain a b) z p := by
    ext t
    change ¬((-z.1+√(2:ℝ) • (-p) t) 0≠-b∧(-z.1+√(2:ℝ) • (-p) t) 0≠-a)↔
      ¬((z.1+√(2:ℝ) • p t) 0≠a∧(z.1+√(2:ℝ) • p t) 0≠b)
    have h : -z.1+√(2:ℝ) • (-p) t=-(z.1+√(2:ℝ) • p t) := by
      simp [ContinuousMap.neg_apply,smul_neg];abel
    rw [h]
    change ¬(-((z.1+√(2:ℝ) • p t) 0)≠-b∧-((z.1+√(2:ℝ) • p t) 0)≠-a)↔
      ¬((z.1+√(2:ℝ) • p t) 0≠a∧(z.1+√(2:ℝ) • p t) 0≠b)
    simp only [ne_eq,neg_inj,and_comm]
  unfold staticPairTime exitTime
  rw [he]

theorem staticPairEnd_reflect (a b:ℝ) (z:SpaceTime 1) (p:SpatialPath 1) :
    staticPairEnd (-b) (-a) (-z.1,z.2) (-p)= -staticPairEnd a b z p := by
  unfold staticPairEnd
  rw [staticPairTime_reflect]
  simp [physicalPos,ContinuousMap.neg_apply,smul_neg] <;> ring


end Caloric.Actual
