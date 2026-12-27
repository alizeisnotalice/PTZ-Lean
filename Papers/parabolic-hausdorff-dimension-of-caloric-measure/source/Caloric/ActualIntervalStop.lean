import Caloric.ActualIntervalMoments

/-! Draft true capped interval first-exit moments and finite mean
exit time. Proof uses the actual stopped entire-future law and
unconditional Gaussian moments. No abstract martingale theorem
with unverified stopping hypotheses is used. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def cappedIntervalTime (a b : ℝ) (z : SpaceTime 1) (t : ℝ≥0) (p : SpatialPath 1) : ℝ≥0 :=
  (min (t:ℝ≥0∞) (exitTime .forward (intervalDomain a b) z p)).toNNReal

def cappedIntervalPos (a b : ℝ) (z : SpaceTime 1) (t : ℝ≥0) (p : SpatialPath 1) : ℝ :=
  (physicalPos z.1 (cappedIntervalTime a b z t p) p) 0

theorem cappedIntervalTime_measurable (a b : ℝ) (z : SpaceTime 1) (t : ℝ≥0) :
    Measurable (cappedIntervalTime a b z t) :=
  ENNReal.measurable_toNNReal.comp (measurable_const.min
    (exitTime_measurable (intervalDomain_open a b) z))

theorem cappedIntervalTime_le (a b : ℝ) (z : SpaceTime 1) (t : ℝ≥0) (p : SpatialPath 1) :
    cappedIntervalTime a b z t p≤t := by
  unfold cappedIntervalTime
  exact_mod_cast (show (↑((min (t:ℝ≥0∞) (exitTime .forward
    (intervalDomain a b) z p)).toNNReal):ℝ≥0∞)≤t by
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
      exact min_le_left _ _)

theorem cappedIntervalPos_measurable (a b : ℝ) (z : SpaceTime 1) (t : ℝ≥0) :
    Measurable (cappedIntervalPos a b z t) := by
  have h := (actualState_joint_continuous z.1).measurable.comp
    (measurable_id.prodMk (cappedIntervalTime_measurable a b z t))
  exact (PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp (measurable_snd.comp h)

theorem cappedIntervalTime_on_exit {a b : ℝ} {z : SpaceTime 1} {t : ℝ≥0} {p : SpatialPath 1}
    (hp : p∈exitBefore .forward (intervalDomain a b) z t) :
    cappedIntervalTime a b z t p=(exitTime .forward (intervalDomain a b) z p).toNNReal := by
  unfold cappedIntervalTime
  rw [min_eq_right (show exitTime .forward (intervalDomain a b) z p≤t from hp.le)]

theorem cappedIntervalTime_on_survive {a b : ℝ} {z : SpaceTime 1} {t : ℝ≥0} {p : SpatialPath 1}
    (hp : p∉exitBefore .forward (intervalDomain a b) z t) :
    cappedIntervalTime a b z t p=t := by
  change ¬exitTime .forward (intervalDomain a b) z p<(t:ℝ≥0∞) at hp
  simp [cappedIntervalTime,min_eq_left (le_of_not_gt hp)]

theorem cappedIntervalPos_range {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b)
    (t : ℝ≥0) {p : SpatialPath 1} (hp : p 0=0) :
    cappedIntervalPos a b z t p∈Icc a b := by
  let Ω := intervalDomain a b
  let τ := exitTime .forward Ω z p
  let s := cappedIntervalTime a b z t p
  by_cases h:τ≤(t:ℝ≥0∞)
  · have hf := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have hh := exitPoint_mem_frontier (c:=.forward) (intervalDomain_open a b) hz hp hf
    have hAB : a<b := hz.1.trans hz.2
    have he : s=τ.toNNReal := by unfold s cappedIntervalTime τ;rw [min_eq_right h]
    have hEnds := interval_frontier_endpoints a b hh
    change (physicalPos z.1 s p) 0∈Icc a b
    rw [he]
    change (exitPoint .forward Ω z p).1 0∈Icc a b
    rcases hEnds with hA|hB
    · rw [hA];exact ⟨le_rfl,hAB.le⟩
    · rw [hB];exact ⟨hAB.le,le_rfl⟩
  · have hs : s=t := by
      change (min (t:ℝ≥0∞) τ).toNNReal=t
      rw [min_eq_left (le_of_not_ge h),ENNReal.toNNReal_coe]
    have hIn : trajectory .forward z p t∈Ω := by
      by_contra hn
      exact h ((exitTime_le_iff_hit (intervalDomain_open a b) z p t).2 ⟨_,le_rfl,hn⟩)
    change (physicalPos z.1 s p) 0∈Icc a b
    rw [hs]
    exact ⟨hIn.1.le,hIn.2.le⟩

theorem cappedIntervalTime_integrable (a b : ℝ) (z : SpaceTime 1) (t : ℝ≥0) :
    Integrable (fun p=>(cappedIntervalTime a b z t p:ℝ)) (wienerMeasure 1) :=
  Integrable.of_bound (NNReal.continuous_coe.measurable.comp (cappedIntervalTime_measurable a b z t)).aestronglyMeasurable t
    (ae_of_all _ fun p=>by rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)];exact_mod_cast cappedIntervalTime_le a b z t p)

theorem cappedIntervalPos_integrable {a b : ℝ} {z : SpaceTime 1}
    (hz : z∈intervalDomain a b) (t : ℝ≥0) :
    Integrable (cappedIntervalPos a b z t) (wienerMeasure 1) := by
  apply Integrable.of_bound (cappedIntervalPos_measurable a b z t).aestronglyMeasurable (max |a| |b|)
  filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
  have h := cappedIntervalPos_range hz t hp
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans h.1),
    h.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩

theorem cappedIntervalPos_sq_integrable {a b : ℝ} {z : SpaceTime 1}
    (hz : z∈intervalDomain a b) (t : ℝ≥0) :
    Integrable (fun p=>(cappedIntervalPos a b z t p)^2) (wienerMeasure 1) := by
  apply Integrable.of_bound ((cappedIntervalPos_measurable a b z t).pow_const 2).aestronglyMeasurable ((max |a| |b|)^2)
  filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
  have h := cappedIntervalPos_range hz t hp
  have hAbs : |cappedIntervalPos a b z t p|≤max |a| |b| :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans h.1),
      h.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hAbs 2

/-- Exact first moment of the actual continuous stopped position. -/
theorem actual_interval_stopped_mean {a b : ℝ} {z : SpaceTime 1}
    (hz : z∈intervalDomain a b) {t : ℝ≥0} (ht : 0<t) :
    (∫ p,cappedIntervalPos a b z t p ∂wienerMeasure 1)=z.1 0 := by
  let P := wienerMeasure 1
  let A := exitBefore .forward (intervalDomain a b) z t
  let X (p : SpatialPath 1) := (physicalPos z.1 t p) 0
  let Y := cappedIntervalPos a b z t
  have hA := exitBefore_measurable (c:=.forward) (intervalDomain_open a b) z t
  have hX := actual_coordinate_integrable z.1 t
  have hY := cappedIntervalPos_integrable hz t
  have hSame : (∫ p in Aᶜ,X p ∂P)=∫ p in Aᶜ,Y p ∂P := by
    apply setIntegral_congr_fun hA.compl
    intro p hp
    simp only [Y,cappedIntervalPos,cappedIntervalTime_on_survive hp,X]
  have hExit : (∫ p in A,X p ∂P)=∫ p in A,Y p ∂P := by
    rw [actual_strict_exit_first_moment (c:=.forward) (intervalDomain_open a b) (intervalDomain_compl_nonempty a b) hz ht]
    apply setIntegral_congr_fun hA
    intro p hp
    simp only [Y,cappedIntervalPos,cappedIntervalTime_on_exit hp]
  change (∫ p,Y p ∂P)=_
  rw [←integral_add_compl hA hY,←hExit,←hSame,integral_add_compl hA hX]
  exact actual_coordinate_moment_one z.1 t

/-- Exact second moment identity of the actual stopped process:
E Y² = x² + 2 E[min(t,τ)]. -/
theorem actual_interval_stopped_second {a b : ℝ} {z : SpaceTime 1}
    (hz : z∈intervalDomain a b) {t : ℝ≥0} (ht : 0<t) :
    (∫ p,(cappedIntervalPos a b z t p)^2 ∂wienerMeasure 1)=
      (z.1 0)^2+2*(∫ p,(cappedIntervalTime a b z t p:ℝ) ∂wienerMeasure 1) := by
  let P := wienerMeasure 1
  let A := exitBefore .forward (intervalDomain a b) z t
  let X (p : SpatialPath 1) := ((physicalPos z.1 t p) 0)^2
  let Y (p : SpatialPath 1) := (cappedIntervalPos a b z t p)^2
  let W (p : SpatialPath 1) := (cappedIntervalTime a b z t p:ℝ)
  have hA := exitBefore_measurable (c:=.forward) (intervalDomain_open a b) z t
  have hX := actual_coordinate_sq_integrable z.1 t
  have hY := cappedIntervalPos_sq_integrable hz t
  have hW := cappedIntervalTime_integrable a b z t
  have hR : Integrable (fun p=>2*((t:ℝ)-W p)) P :=
    ((integrable_const _).sub hW).const_mul _
  let Z (p : SpatialPath 1) := Y p+2*((t:ℝ)-W p)
  have hZ : Integrable Z P := hY.add hR
  have hSame : (∫ p in Aᶜ,X p ∂P)=∫ p in Aᶜ,Z p ∂P := by
    apply setIntegral_congr_fun hA.compl
    intro p hp
    simp [Z,Y,W,cappedIntervalPos,cappedIntervalTime_on_survive hp,X]
  have hExit : (∫ p in A,X p ∂P)=∫ p in A,Z p ∂P := by
    rw [actual_strict_exit_second_moment (c:=.forward) (intervalDomain_open a b) (intervalDomain_compl_nonempty a b) hz ht]
    apply setIntegral_congr_fun hA
    intro p hp
    have hlt : exitTime .forward (intervalDomain a b) z p<(t:ℝ≥0∞) := hp
    have hfin := ne_top_of_lt hlt
    have hs : (exitTime .forward (intervalDomain a b) z p).toNNReal≤t := by
      have hh : (↑((exitTime .forward (intervalDomain a b) z p).toNNReal):ℝ≥0∞)≤t := by
        rw [ENNReal.coe_toNNReal hfin]
        exact hlt.le
      exact_mod_cast hh
    simp [Z,Y,W,cappedIntervalPos,cappedIntervalTime_on_exit hp,NNReal.coe_sub hs]
  have hEq : (∫p,X p ∂P)=∫p,Z p ∂P := by
    rw [←integral_add_compl hA hX,hExit,hSame,integral_add_compl hA hZ]
  have hM := actual_coordinate_moment_two z.1 t
  change (∫ p,X p ∂P)=_ at hM
  rw [hEq] at hM
  unfold Z at hM
  rw [integral_add hY hR,MeasureTheory.integral_const_mul,integral_sub (integrable_const _) hW] at hM
  simp only [integral_const,probReal_univ,one_smul] at hM
  change (∫ p,Y p ∂P)=(z.1 0)^2+2*(∫ p,W p ∂P)
  linarith

theorem actual_interval_capped_mean_upper {a b : ℝ} {z : SpaceTime 1}
    (hz : z∈intervalDomain a b) {t : ℝ≥0} (ht : 0<t) :
    (∫ p,(cappedIntervalTime a b z t p:ℝ) ∂wienerMeasure 1)≤
      (z.1 0-a)*(b-z.1 0)/2 := by
  let P := wienerMeasure 1
  let Y := cappedIntervalPos a b z t
  have hPoint : ∀ᵐ p ∂P,(Y p)^2≤(a+b)*Y p-a*b := by
    filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
    have h := cappedIntervalPos_range hz t hp
    nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
  have hI := (cappedIntervalPos_integrable hz t).const_mul (a+b)
  have h := integral_mono_ae (cappedIntervalPos_sq_integrable hz t)
    (hI.sub (integrable_const _)) hPoint
  change (∫ p,(Y p)^2 ∂P)≤∫ p,(a+b)*Y p-a*b ∂P at h
  rw [integral_sub hI (integrable_const _),MeasureTheory.integral_const_mul,
    integral_const,probReal_univ,one_smul,actual_interval_stopped_mean hz ht,
    actual_interval_stopped_second hz ht] at h
  nlinarith

theorem actual_interval_survival {a b : ℝ} {z : SpaceTime 1}
    (hz : z∈intervalDomain a b) {t : ℝ≥0} (ht : 0<t) :
    (wienerMeasure 1).real {p| (t:ℝ≥0∞)≤exitTime .forward (intervalDomain a b) z p}≤
      (b-a)^2/(8*(t:ℝ)) := by
  let P := wienerMeasure 1
  let A := {p| (t:ℝ≥0∞)≤exitTime .forward (intervalDomain a b) z p}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (exitTime_measurable (intervalDomain_open a b) z)
  have hI : Integrable (A.indicator (fun _ : SpatialPath 1=>(t:ℝ))) P :=
    (integrable_const _).indicator hA
  have h : (∫ p,A.indicator (fun _=>(t:ℝ)) p ∂P)≤
      ∫ p,(cappedIntervalTime a b z t p:ℝ) ∂P := by
    apply integral_mono hI (cappedIntervalTime_integrable a b z t)
    intro p
    by_cases hp:p∈A
    · have hpt : p∉exitBefore .forward (intervalDomain a b) z t := by
        change ¬exitTime .forward (intervalDomain a b) z p<(t:ℝ≥0∞)
        exact not_lt.mpr hp
      rw [indicator_of_mem hp]
      change (t:ℝ)≤(cappedIntervalTime a b z t p:ℝ)
      rw [cappedIntervalTime_on_survive hpt]
    · simp [hp]
  rw [integral_indicator hA,integral_const,smul_eq_mul] at h
  change ((P.restrict A) univ).toReal*(t:ℝ)≤_ at h
  rw [Measure.restrict_apply_univ] at h
  have h2 := h.trans (actual_interval_capped_mean_upper hz ht)
  have h3 : (z.1 0-a)*(b-z.1 0)/2≤(b-a)^2/8 := by nlinarith [sq_nonneg (2*z.1 0-a-b)]
  change P.real A≤_
  apply (le_div_iff₀ (by positivity)).2
  change P.real A*(t:ℝ)≤_ at h2
  nlinarith [h2.trans h3]

end Caloric.Actual
