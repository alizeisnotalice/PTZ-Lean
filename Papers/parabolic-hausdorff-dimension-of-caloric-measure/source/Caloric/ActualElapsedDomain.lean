import Caloric.ActualGridPotentialStep

/-! True elapsed-domain transport for arbitrary physical pole and
both choices of time orientation. Preserves actual geometry and the
first hitting law, rather than taking the forward origin case as an
assumption. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

def unelapsedCoordinate {n : ℕ} (c : Clock) (z u : SpaceTime n) : SpaceTime n :=
  (z.1+u.1,timeMake (match c with
    | .forward=>timeValue z.2+timeValue u.2
    | .backward=>timeValue z.2-timeValue u.2))

theorem elapsed_unelapsed {n : ℕ} (c : Clock) (z u : SpaceTime n) :
    elapsedCoordinate c z (unelapsedCoordinate c z u)=u := by
  apply Prod.ext
  · simp [elapsedCoordinate,unelapsedCoordinate]
  · cases c <;> simp [elapsedCoordinate,unelapsedCoordinate] <;>
      first | exact timeMake_value _ | calc
        _=timeMake (timeValue u.2) := congrArg timeMake (by ring)
        _=u.2 := timeMake_value _

theorem unelapsed_elapsed {n : ℕ} (c : Clock) (z u : SpaceTime n) :
    unelapsedCoordinate c z (elapsedCoordinate c z u)=u := by
  apply Prod.ext
  · simp [elapsedCoordinate,unelapsedCoordinate] <;> abel
  · cases c <;> simp [elapsedCoordinate,unelapsedCoordinate] <;>
      first | exact timeMake_value _ | calc
        _=timeMake (timeValue u.2) := congrArg timeMake (by ring)
        _=u.2 := timeMake_value _

theorem unelapsedCoordinate_isometry {n : ℕ} (c : Clock) (z : SpaceTime n) :
    Isometry (unelapsedCoordinate c z) := by
  apply Isometry.of_dist_eq
  intro u v
  have h := (elapsedCoordinate_isometry c z).dist_eq (unelapsedCoordinate c z u) (unelapsedCoordinate c z v)
  simpa [elapsed_unelapsed] using h.symm

def elapsedCoordinateHomeomorph {n : ℕ} (c : Clock) (z : SpaceTime n) : SpaceTime n≃ₜ SpaceTime n where
  toFun := elapsedCoordinate c z
  invFun := unelapsedCoordinate c z
  left_inv := unelapsed_elapsed c z
  right_inv := elapsed_unelapsed c z
  continuous_toFun := (elapsedCoordinate_isometry c z).continuous
  continuous_invFun := (unelapsedCoordinate_isometry c z).continuous

def actualElapsedDomain {n : ℕ} (c : Clock) (z : SpaceTime n) (Ω : Set (SpaceTime n)) : Set (SpaceTime n) :=
  unelapsedCoordinate c z ⁻¹' Ω

theorem actualElapsedDomain_open {n : ℕ} {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω)
    (c : Clock) (z : SpaceTime n) : IsOpen (actualElapsedDomain c z Ω) :=
  hΩ.preimage (unelapsedCoordinate_isometry c z).continuous

theorem actualElapsedDomain_origin {n : ℕ} {Ω : Set (SpaceTime n)} {z : SpaceTime n}
    (hz : z∈Ω) (c : Clock) : originST n∈actualElapsedDomain c z Ω := by
  have he : unelapsedCoordinate c z (originST n)=z := by
    cases c <;> simp [unelapsedCoordinate,originST,paraMake]
  change unelapsedCoordinate c z (originST n)∈Ω
  rw [he]
  exact hz

theorem actualElapsedDomain_compl_nonempty {n : ℕ} {Ω : Set (SpaceTime n)} (hC : Ωᶜ.Nonempty)
    (c : Clock) (z : SpaceTime n) : (actualElapsedDomain c z Ω)ᶜ.Nonempty := by
  obtain ⟨w,hw⟩ := hC
  refine ⟨elapsedCoordinate c z w,?_⟩
  change unelapsedCoordinate c z (elapsedCoordinate c z w)∈Ωᶜ
  rw [unelapsed_elapsed]
  exact hw

theorem unelapsed_trajectory_origin {n : ℕ} (c : Clock) (z : SpaceTime n)
    (p : SpatialPath n) (t : ℝ≥0) :
    unelapsedCoordinate c z (trajectory .forward (originST n) p t)=trajectory c z p t := by
  rw [trajectory_origin_forward]
  cases c <;> simp [unelapsedCoordinate,trajectory,clockTime,paraMake,physicalPos]

theorem elapsed_actual_exitTime {n : ℕ} (c : Clock) (z : SpaceTime n)
    (Ω : Set (SpaceTime n)) (p : SpatialPath n) :
    exitTime .forward (actualElapsedDomain c z Ω) (originST n) p=exitTime c Ω z p := by
  have he : hitTimes .forward (actualElapsedDomain c z Ω) (originST n) p=hitTimes c Ω z p := by
    ext t
    change (unelapsedCoordinate c z (trajectory .forward (originST n) p t)∉Ω)↔trajectory c z p t∉Ω
    rw [unelapsed_trajectory_origin]
  unfold exitTime
  rw [he]

/-- The genuine elapsed first-exit measure is exactly the forward
origin exit measure in the physically transported domain. This
allows every dimension estimate in elapsed coordinates to recover
both original heat clocks without changing the underlying law. -/
theorem elapsedExitMeasure_origin {n : ℕ} (P : Measure (SpatialPath n)) (c : Clock)
    (z : SpaceTime n) (Ω : Set (SpaceTime n)) :
    elapsedExitMeasure P c Ω z=caloricMeasure P .forward (actualElapsedDomain c z Ω) (originST n) := by
  unfold elapsedExitMeasure caloricMeasure
  have hset : finiteExitSet c Ω z=finiteExitSet .forward (actualElapsedDomain c z Ω) (originST n) := by
    ext p
    simp [finiteExitSet,elapsed_actual_exitTime]
  rw [hset]
  congr 1
  funext p
  unfold elapsedExitPoint exitPoint
  rw [elapsed_actual_exitTime,trajectory_origin_forward]
  simp [paraMake,ENNReal.coe_toNNReal_eq_toReal]

end Caloric.Actual
