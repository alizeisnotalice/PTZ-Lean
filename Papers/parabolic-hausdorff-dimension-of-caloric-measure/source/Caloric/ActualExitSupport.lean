import Caloric.ActualFirstExit
import Mathlib.Topology.Order.LeftRightNhds

/-! Actual first exit is at positive time on the genuine topological
boundary, with exact time reflection and bounded-horizon semantics.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory

theorem exitTime_pos_of_start_inside {n : ℕ} {c : Clock}
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) {z : SpaceTime n} (hz : z∈Ω)
    {p : SpatialPath n} (hp : p 0=0) :
    0<exitTime c Ω z p := by
  by_contra! h
  have hzero : exitTime c Ω z p=0 := le_antisymm h zero_le
  have hfinite : exitTime c Ω z p≠∞ := by simp [hzero]
  have hleast := exitTime_isLeast hΩ hfinite
  have hn := hleast.1
  rw [hzero,ENNReal.toNNReal_zero] at hn
  exact hn (by rw [trajectory_zero c z p hp];exact hz)

theorem trajectory_before_exit_mem {n : ℕ} {c : Clock}
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) {z : SpaceTime n}
    {p : SpatialPath n} {u : ℝ≥0} (hu : (u:ℝ≥0∞)<exitTime c Ω z p) :
    trajectory c z p u∈Ω := by
  by_contra hn
  have hhit : u∈hitTimes c Ω z p := hn
  have hle := (exitTime_le_iff_hit hΩ z p u).2 ⟨u,le_rfl,hhit⟩
  exact hu.not_ge hle

theorem exitPoint_mem_frontier {n : ℕ} {c : Clock}
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) {z : SpaceTime n} (hz : z∈Ω)
    {p : SpatialPath n} (hp : p 0=0) (hfin : exitTime c Ω z p≠∞) :
    exitPoint c Ω z p∈frontier Ω := by
  let τ := (exitTime c Ω z p).toNNReal
  have hτ : 0<τ := by
    have h := exitTime_pos_of_start_inside (c:=c) hΩ hz hp
    exact ENNReal.toNNReal_pos h.ne' hfin
  have hcl : IsClosed (trajectory c z p ⁻¹' closure Ω) :=
    isClosed_closure.preimage (continuous_trajectory c z p)
  have hsub : Ioo 0 τ⊆trajectory c z p ⁻¹' closure Ω := by
    intro u hu
    apply subset_closure
    apply trajectory_before_exit_mem hΩ
    rw [←ENNReal.coe_toNNReal hfin]
    exact_mod_cast hu.2
  have hτcl : τ∈closure (Ioo 0 τ) := by
    rw [closure_Ioo hτ.ne]
    exact ⟨hτ.le,le_rfl⟩
  have h := closure_minimal hsub hcl hτcl
  rw [frontier,hΩ.interior_eq]
  exact ⟨h,(exitTime_isLeast hΩ hfin).1⟩

theorem caloricMeasure_frontier_full {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) {c : Clock} {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω)
    {z : SpaceTime n} (hz : z∈Ω) :
    caloricMeasure P c Ω z (frontier Ω)ᶜ=0 := by
  rw [caloricMeasure_apply P hΩ z isClosed_frontier.measurableSet.compl]
  apply measure_mono_null (t:= {p : SpatialPath n | p 0≠0})
  · intro p hp
    have hfin : exitTime c Ω z p≠∞ := hp.2
    by_contra hn
    exact hp.1 (exitPoint_mem_frontier hΩ hz (not_not.mp hn) hfin)
  · exact ae_iff.mp (wiener_zero_ae hP)

theorem exitTime_le_of_outside_at {n : ℕ} {c : Clock}
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (z : SpaceTime n) (p : SpatialPath n)
    (R : ℝ≥0) (h : trajectory c z p R∉Ω) :
    exitTime c Ω z p≤(R:ℝ≥0∞) :=
  (exitTime_le_iff_hit hΩ z p R).2 ⟨R,le_rfl,h⟩

/-- Literal domain bounded in its time projection; every path exits
by the time-width, including paths that start outside. -/
theorem exitTime_le_time_width {n : ℕ} {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω)
    {a b : ℝ} (hab : a<b) (hTime : ∀ z∈Ω,timeValue z.2∈Ioo a b)
    (c : Clock) {z : SpaceTime n} (hz : z∈Ω) (p : SpatialPath n) :
    exitTime c Ω z p≤(ENNReal.ofReal (b-a)) := by
  let R := Real.toNNReal (b-a)
  have hR : (R:ℝ)=b-a := Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)
  have hOut : trajectory c z p R∉Ω := by
    intro h
    have ht := hTime _ h
    have htz := hTime z hz
    cases c <;> simp [trajectory,clockTime,hR] at ht <;> linarith [htz.1,htz.2,ht.1,ht.2]
  have h := exitTime_le_of_outside_at hΩ z p R hOut
  exact h

theorem caloricMeasure_probability_of_time_width {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω)
    {a b : ℝ} (hab : a<b) (hTime : ∀ z∈Ω,timeValue z.2∈Ioo a b)
    (c : Clock) {z : SpaceTime n} (hz : z∈Ω) :
    IsProbabilityMeasure (caloricMeasure P c Ω z) := by
  letI := hP.probability
  constructor
  rw [caloricMeasure_total P hΩ z]
  have he : finiteExitSet c Ω z=univ := by
    apply eq_univ_of_forall
    intro p
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (exitTime_le_time_width hΩ hab hTime c hz p)
  rw [he,measure_univ]

def oppositeClock : Clock→Clock
  | .backward=>.forward
  | .forward=>.backward

theorem timeReflect_trajectory {n : ℕ} (c : Clock) (z : SpaceTime n)
    (p : SpatialPath n) (t : ℝ≥0) :
    timeReflect (trajectory c z p t)=trajectory (oppositeClock c) (timeReflect z) p t := by
  cases c <;> simp [timeReflect,trajectory,clockTime,oppositeClock] <;> ring

theorem reflection_hitTimes {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n))
    (z : SpaceTime n) (p : SpatialPath n) :
    hitTimes (oppositeClock c) (timeReflect '' Ω) (timeReflect z) p=hitTimes c Ω z p := by
  ext t
  unfold hitTimes
  simp only [mem_setOf_eq,←timeReflect_trajectory]
  constructor
  · contrapose!
    intro h
    exact mem_image_of_mem _ h
  · contrapose!
    rintro ⟨w,hw,he⟩
    exact (timeReflect_involutive.injective he) ▸ hw

theorem reflection_exitTime {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n))
    (z : SpaceTime n) (p : SpatialPath n) :
    exitTime (oppositeClock c) (timeReflect '' Ω) (timeReflect z) p=exitTime c Ω z p := by
  unfold exitTime
  rw [reflection_hitTimes]

theorem reflection_exitPoint {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n))
    (z : SpaceTime n) (p : SpatialPath n) :
    exitPoint (oppositeClock c) (timeReflect '' Ω) (timeReflect z) p=timeReflect (exitPoint c Ω z p) := by
  unfold exitPoint
  rw [reflection_exitTime,timeReflect_trajectory]

theorem reflection_caloricMeasure {n : ℕ} (P : Measure (SpatialPath n))
    (c : Clock) {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (z : SpaceTime n) :
    caloricMeasure P (oppositeClock c) (timeReflect '' Ω) (timeReflect z)=
      Measure.map timeReflect (caloricMeasure P c Ω z) := by
  have hF : Measurable (@timeReflect n) := timeReflect_isometry.continuous.measurable
  have he : finiteExitSet (oppositeClock c) (timeReflect '' Ω) (timeReflect z)=finiteExitSet c Ω z := by
    ext p
    simp [finiteExitSet,reflection_exitTime]
  unfold caloricMeasure
  rw [he,Measure.map_map hF (exitPoint_measurable hΩ z)]
  congr 1
  funext p
  exact reflection_exitPoint c Ω z p

end Caloric.Actual
