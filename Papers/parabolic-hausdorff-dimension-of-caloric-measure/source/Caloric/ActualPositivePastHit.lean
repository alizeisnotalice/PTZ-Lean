import Caloric.ActualBrownianGerm
import Caloric.ActualPastEvents

/-! Exact positive-time compact-window hit events are measurable in the
actual finite past, not just in the full path sigma algebra. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory

abbrev IntervalClock (a b : ℝ≥0) (_ : a≤b) := Icc a b

instance {a b:ℝ≥0} (hab:a≤b) : Nonempty (IntervalClock a b hab) := ⟨⟨a,le_rfl,hab⟩⟩

instance {a b:ℝ≥0} (hab:a≤b) : CompactSpace (IntervalClock a b hab) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

def intervalPastEmbed {s a b:ℝ≥0}{hab:a≤b}(hbs:b≤s)(t:IntervalClock a b hab):PastClock s :=
  ⟨t.val,t.property.2.trans hbs⟩

/-- Measurable hitting test on raw coordinate past values. This is
only a test of the actual continuous past for Brownian paths, not a
claim that arbitrary raw paths attain their infimum. -/
def pastIntervalHitEvent {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (s a b : ℝ≥0) (hab:a≤b) (hbs:b≤s) : Set (CoordinatePast n s) :=
  ⋂ k : ℕ,⋃ j : ℕ,{h | infDist (pastTrajectory c z h (intervalPastEmbed hbs (TopologicalSpace.denseSeq (IntervalClock a b hab) j))) Ωᶜ<
    (1:ℝ)/(k+1)}

theorem pastIntervalHitEvent_measurable {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (z : SpaceTime n)
    (s a b : ℝ≥0) (hab:a≤b) (hbs:b≤s) : MeasurableSet (pastIntervalHitEvent c Ω z s a b hab hbs) := by
  unfold pastIntervalHitEvent
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro j
  exact measurableSet_lt ((continuous_infDist_pt Ωᶜ).measurable.comp
    (pastTrajectory_measurable c z _)) measurable_const

/-- For continuous paths the dense evaluation test is exactly a
true finite-horizon hit of the complement, including tangential
contacts not caught by any particular rational time. -/
theorem pastIntervalHitEvent_iff_hit {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) (z : SpaceTime n) (s a b : ℝ≥0) (hab:a≤b) (hbs:b≤s) (p : SpatialPath n) :
    coordPast s p∈pastIntervalHitEvent c Ω z s a b hab hbs↔∃ t∈Icc a b,t∈hitTimes c Ω z p := by
  let H : IntervalClock a b hab→ℝ := fun u=>infDist (trajectory c z p u.val) Ωᶜ
  have hH : Continuous H := (continuous_infDist_pt Ωᶜ).comp
    ((continuous_trajectory c z p).comp continuous_subtype_val)
  have he (j : ℕ) : infDist (pastTrajectory c z (coordPast s p)
      (intervalPastEmbed hbs (TopologicalSpace.denseSeq (IntervalClock a b hab) j))) Ωᶜ=H (TopologicalSpace.denseSeq (IntervalClock a b hab) j) := by
    rw [pastTrajectory_path]
    rfl
  constructor
  · intro h
    obtain ⟨u,hu,hm⟩ := (isCompact_univ : IsCompact (univ : Set (IntervalClock a b hab))).exists_isMinOn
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
      have hj' : H (TopologicalSpace.denseSeq (IntervalClock a b hab) j)<(1:ℝ)/(k+1) := by
        change infDist _ Ωᶜ < _ at hj
        rwa [he] at hj
      exact (not_lt_of_ge (hm (mem_univ _))) (hj'.trans hsmall)
    exact ⟨u.val,u.property,(hΩ.isClosed_compl.mem_iff_infDist_zero hC).mpr hz⟩
  · rintro ⟨t,ht,hout⟩
    let u : IntervalClock a b hab := ⟨t,ht⟩
    have hz : H u=0 := infDist_zero_of_mem hout
    apply mem_iInter.mpr
    intro k
    have hnh : {w : IntervalClock a b hab | H w < (1:ℝ)/(k+1)}∈𝓝 u :=
      (isOpen_lt hH continuous_const).mem_nhds (by change H u<(1:ℝ)/((k:ℝ)+1);rw [hz];exact one_div_pos.mpr (by positivity))
    obtain ⟨w,⟨j,rfl⟩,hw⟩ := (TopologicalSpace.denseRange_denseSeq (IntervalClock a b hab)).inter_nhds_nonempty hnh
    apply mem_iUnion.mpr
    exact ⟨j,by change infDist _ Ωᶜ<_;rw [he];exact hw⟩


end Caloric.Actual
