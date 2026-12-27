import Caloric.ActualExitSupport
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Bases
import Mathlib.Probability.Independence.Basic

/-! Actual Brownian stopping events depend only on the completed
finite-time past, by dense sample evaluations of distance to the
closed complement and compact time minimization. No regular boundary
assumption. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory

abbrev PastClock (s : ℝ≥0) := Set.Iic s

instance (s : ℝ≥0) : Nonempty (PastClock s) := ⟨⟨0,by show (0:ℝ≥0)≤s; exact zero_le⟩⟩

abbrev CoordinatePast (n : ℕ) (s : ℝ≥0) := Fin n→PastClock s→ℝ
abbrev SpatialPast (n : ℕ) (s : ℝ≥0) := PastClock s→Spatial n

def coordPast {n : ℕ} (s : ℝ≥0) (p : SpatialPath n) : CoordinatePast n s :=
  fun i t=>p t.val i

def spatialPastFromCoord {n : ℕ} {s : ℝ≥0} (h : CoordinatePast n s) : SpatialPast n s :=
  fun t=>WithLp.toLp 2 (fun i=>h i t)

theorem coordPast_measurable {n : ℕ} (s : ℝ≥0) : Measurable (@coordPast n s) := by
  exact measurable_pi_iff.mpr (fun i=>measurable_pi_iff.mpr (fun t=>by
    unfold coordPast
    exact (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp
      (ContinuousMap.measurable_eval t.val)))

theorem past_eval_measurable {n : ℕ} {s : ℝ≥0} (t : PastClock s) :
    Measurable (fun h : CoordinatePast n s=>spatialPastFromCoord h t) := by
  unfold spatialPastFromCoord
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  exact measurable_pi_iff.mpr (fun i=>(measurable_pi_apply t).comp (measurable_pi_apply i))

theorem spatialPastFromCoord_path {n : ℕ} (p : SpatialPath n) (s : ℝ≥0) (t : PastClock s) :
    spatialPastFromCoord (coordPast s p) t=p t.val := by
  ext i
  rfl

def pastTrajectory {n : ℕ} (c : Clock) (z : SpaceTime n) {s : ℝ≥0}
    (h : CoordinatePast n s) (t : PastClock s) : SpaceTime n :=
  (z.1+√(2:ℝ) • spatialPastFromCoord h t,timeMake (clockTime c (timeValue z.2) t.val))

theorem pastTrajectory_measurable {n : ℕ} (c : Clock) (z : SpaceTime n) {s : ℝ≥0}
    (t : PastClock s) : Measurable (fun h : CoordinatePast n s=>pastTrajectory c z h t) := by
  unfold pastTrajectory
  have h := past_eval_measurable (n:=n) t
  fun_prop

theorem pastTrajectory_path {n : ℕ} (c : Clock) (z : SpaceTime n) {s : ℝ≥0}
    (p : SpatialPath n) (t : PastClock s) :
    pastTrajectory c z (coordPast s p) t=trajectory c z p t.val := by
  rw [pastTrajectory,trajectory,spatialPastFromCoord_path]

/-- Measurable hitting test on raw coordinate past values. This is
only a test of the actual continuous past for Brownian paths, not a
claim that arbitrary raw paths attain their infimum. -/
def pastHitEvent {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (s : ℝ≥0) : Set (CoordinatePast n s) :=
  ⋂ k : ℕ,⋃ j : ℕ,{h | infDist (pastTrajectory c z h (TopologicalSpace.denseSeq (PastClock s) j)) Ωᶜ<
    (1:ℝ)/(k+1)}

theorem pastHitEvent_measurable {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (s : ℝ≥0) : MeasurableSet (pastHitEvent c Ω z s) := by
  unfold pastHitEvent
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro j
  exact measurableSet_lt ((continuous_infDist_pt Ωᶜ).measurable.comp
    (pastTrajectory_measurable c z _)) measurable_const

/-- For continuous paths the dense evaluation test is exactly a
true finite-horizon hit of the complement, including tangential
contacts not caught by any particular rational time. -/
theorem pastHitEvent_iff_hit {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) (z : SpaceTime n) (s : ℝ≥0) (p : SpatialPath n) :
    coordPast s p∈pastHitEvent c Ω z s↔∃ t≤s,t∈hitTimes c Ω z p := by
  let H : PastClock s→ℝ := fun u=>infDist (trajectory c z p u.val) Ωᶜ
  have hH : Continuous H := (continuous_infDist_pt Ωᶜ).comp
    ((continuous_trajectory c z p).comp continuous_subtype_val)
  have he (j : ℕ) : infDist (pastTrajectory c z (coordPast s p)
      (TopologicalSpace.denseSeq (PastClock s) j)) Ωᶜ=H (TopologicalSpace.denseSeq (PastClock s) j) := by
    rw [pastTrajectory_path]
  constructor
  · intro h
    have hI : Set.Iic s=Icc 0 s := by ext u;simp
    letI : CompactSpace (PastClock s) := isCompact_iff_compactSpace.mp
      (by rw [hI];exact isCompact_Icc : IsCompact (Set.Iic s))
    obtain ⟨u,hu,hm⟩ := (isCompact_univ : IsCompact (univ : Set (PastClock s))).exists_isMinOn
      Set.univ_nonempty hH.continuousOn
    have hz : H u=0 := by
      apply le_antisymm _ infDist_nonneg
      by_contra! hpos
      obtain ⟨k,hk⟩ := exists_nat_gt (1/(H u))
      have hsmall : (1:ℝ)/(k+1)<H u := by
        apply (div_lt_iff₀ (by positivity)).mpr
        have hh := (div_lt_iff₀ hpos).mp hk
        nlinarith
      obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp h k)
      have hj' : H (TopologicalSpace.denseSeq (PastClock s) j)<(1:ℝ)/(k+1) := by
        change infDist _ Ωᶜ < _ at hj
        rwa [he] at hj
      exact (not_lt_of_ge (hm (mem_univ _))) (hj'.trans hsmall)
    exact ⟨u.val,u.property,(hΩ.isClosed_compl.mem_iff_infDist_zero hC).mpr hz⟩
  · rintro ⟨t,ht,hout⟩
    let u : PastClock s := ⟨t,ht⟩
    have hz : H u=0 := infDist_zero_of_mem hout
    apply mem_iInter.mpr
    intro k
    have hnh : {w : PastClock s | H w < (1:ℝ)/(k+1)}∈𝓝 u :=
      (isOpen_lt hH continuous_const).mem_nhds (by change H u<(1:ℝ)/((k:ℝ)+1);rw [hz];exact one_div_pos.mpr (by positivity))
    obtain ⟨w,⟨j,rfl⟩,hw⟩ := (TopologicalSpace.denseRange_denseSeq (PastClock s)).inter_nhds_nonempty hnh
    apply mem_iUnion.mpr
    exact ⟨j,by change infDist _ Ωᶜ<_;rw [he];exact hw⟩

theorem finite_exit_event_past_preimage {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) (z : SpaceTime n) (s : ℝ≥0) :
    {p | exitTime c Ω z p≤(s:ℝ≥0∞)}=coordPast s ⁻¹' pastHitEvent c Ω z s := by
  ext p
  exact (exitTime_le_iff_hit hΩ z p s).trans (pastHitEvent_iff_hit hΩ hC z s p).symm

end Caloric.Actual
