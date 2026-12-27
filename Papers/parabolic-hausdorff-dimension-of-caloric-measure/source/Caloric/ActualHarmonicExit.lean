import Caloric.ActualWienerProduct
import Caloric.ActualExitSupport
import Caloric.ActualAmbientDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Actual spatial Brownian first-exit law. A spatial cylinder is used
only to reuse the already constructed continuous Wiener path and first
exit measurability, not as a dimension assumption. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric

def harmonicCylinder {n : ℕ} (D : Set (Spatial n)) : Set (SpaceTime n) :=
  Prod.fst ⁻¹' D

def harmonicPole {n : ℕ} (x : Spatial n) : SpaceTime n :=
  (x,timeMake 0)

theorem harmonicCylinder_open {n : ℕ} {D : Set (Spatial n)}
    (hD : IsOpen D) : IsOpen (harmonicCylinder D) :=
  hD.preimage continuous_fst

theorem harmonicPole_mem {n : ℕ} {D : Set (Spatial n)} {x : Spatial n} :
    harmonicPole x ∈ harmonicCylinder D ↔ x ∈ D := Iff.rfl

def harmonicExitTime {n : ℕ} (D : Set (Spatial n)) (x : Spatial n)
    (p : SpatialPath n) : ℝ≥0∞ :=
  exitTime .forward (harmonicCylinder D) (harmonicPole x) p

def harmonicExitPoint {n : ℕ} (D : Set (Spatial n)) (x : Spatial n)
    (p : SpatialPath n) : Spatial n :=
  (exitPoint .forward (harmonicCylinder D) (harmonicPole x) p).1

theorem harmonicExitTime_measurable {n : ℕ} {D : Set (Spatial n)}
    (hD : IsOpen D) (x : Spatial n) : Measurable (harmonicExitTime D x) :=
  exitTime_measurable (harmonicCylinder_open hD) (harmonicPole x)

theorem harmonicExitPoint_measurable {n : ℕ} {D : Set (Spatial n)}
    (hD : IsOpen D) (x : Spatial n) : Measurable (harmonicExitPoint D x) :=
  measurable_fst.comp (exitPoint_measurable (harmonicCylinder_open hD) (harmonicPole x))

theorem harmonicExitPoint_formula {n : ℕ} (D : Set (Spatial n)) (x : Spatial n)
    (p : SpatialPath n) :
    harmonicExitPoint D x p = x + √(2:ℝ) • p ((harmonicExitTime D x p).toNNReal) := rfl

/-- The usual (possibly subprobability, if escape is possible) first
boundary hitting distribution of genuine Brownian motion in a spatial
open set. For dimensions 1 and 2 nonzero laws are the harmonic measures
of the nonpolar components; the connection to analytic Perron measure
is a distinct classical potential-theoretic identification. -/
def harmonicMeasure {n : ℕ} (D : Set (Spatial n)) (x : Spatial n) :
    Measure (Spatial n) :=
  Measure.map (harmonicExitPoint D x)
    ((wienerMeasure n).restrict {p | harmonicExitTime D x p ≠ ∞})

theorem harmonicMeasure_apply {n : ℕ} {D : Set (Spatial n)}
    (hD : IsOpen D) (x : Spatial n) {E : Set (Spatial n)} (hE : MeasurableSet E) :
    harmonicMeasure D x E =
      wienerMeasure n ((harmonicExitPoint D x ⁻¹' E) ∩ {p | harmonicExitTime D x p ≠ ∞}) := by
  rw [harmonicMeasure,Measure.map_apply (harmonicExitPoint_measurable hD x) hE,
    Measure.restrict_apply (harmonicExitPoint_measurable hD x hE)]

theorem harmonicMeasure_eq_spatial_pushforward {n : ℕ} {D : Set (Spatial n)}
    (hD : IsOpen D) (x : Spatial n) :
    harmonicMeasure D x =
      Measure.map Prod.fst (caloricMeasure (wienerMeasure n) .forward
        (harmonicCylinder D) (harmonicPole x)) := by
  unfold caloricMeasure harmonicMeasure
  rw [Measure.map_map measurable_fst (exitPoint_measurable (harmonicCylinder_open hD) (harmonicPole x))]
  rfl

theorem harmonic_before_exit {n : ℕ} {D : Set (Spatial n)} (hD : IsOpen D)
    {x : Spatial n} {p : SpatialPath n} {u : ℝ≥0}
    (hu : (u:ℝ≥0∞) < harmonicExitTime D x p) :
    x + √(2:ℝ) • p u ∈ D :=
  trajectory_before_exit_mem (harmonicCylinder_open hD) hu

theorem harmonic_exit_outside {n : ℕ} {D : Set (Spatial n)} (hD : IsOpen D)
    {x : Spatial n} {p : SpatialPath n} (hτ : harmonicExitTime D x p ≠ ∞) :
    harmonicExitPoint D x p ∉ D :=
  (exitTime_isLeast (harmonicCylinder_open hD) hτ).1

theorem harmonicMeasure_total {n : ℕ} {D : Set (Spatial n)} (hD : IsOpen D) (x : Spatial n) :
    harmonicMeasure D x univ = wienerMeasure n {p | harmonicExitTime D x p ≠ ∞} := by
  rw [harmonicMeasure_apply hD x MeasurableSet.univ,preimage_univ,univ_inter]

/-- A bounded actual spatial ball has nonzero boundary hitting law.
One positive-probability Gaussian displacement outside the ball suffices;
no recurrence theorem is used for this witness. -/
theorem harmonicMeasure_ball_nonzero {n : ℕ} (hn : 0<n) :
    harmonicMeasure (ball (0:Spatial n) 1) 0 ≠ 0 := by
  let i : Fin n := ⟨0,hn⟩
  let A : Set (SpatialPath n) := {p | 2 < p 1 i}
  have hA : 0 < wienerMeasure n A := by
    have h := (scalar_wiener_brownian n i).hasLaw_eval (1:ℝ≥0)
    have hmap := h.map_eq
    have hm : Measurable (fun p : SpatialPath n=>p 1 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp (ContinuousMap.measurable_eval 1)
    rw [show A=(fun p : SpatialPath n=>p 1 i) ⁻¹' Ioi (2:ℝ) from rfl,
      ←Measure.map_apply hm measurableSet_Ioi,hmap]
    by_contra! hzero
    have hz : gaussianReal 0 1 (Ioi (2:ℝ))=0 := le_antisymm hzero zero_le
    have hvol := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0)≠0) hz
    rw [Real.volume_Ioi] at hvol
    exact ENNReal.top_ne_zero hvol
  have hsub : A ⊆ {p | harmonicExitTime (ball (0:Spatial n) 1) 0 p ≠ ∞} := by
    intro p hp
    have hp' : 2 < p 1 i := hp
    have hcoord : |(√(2:ℝ) • p 1) i| ≤ ‖√(2:ℝ) • p 1‖ := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p:=2) (√(2:ℝ) • p 1) i)
    have hs : 1 < √(2:ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hout : (0:Spatial n)+√(2:ℝ) • p 1 ∉ ball (0:Spatial n) 1 := by
      simp only [zero_add,mem_ball,dist_zero_right]
      intro hnorm
      have ha : 1 < √(2:ℝ) * p 1 i := by
        have hh := mul_lt_mul_of_pos_left hp' (by linarith [hs] : 0 < √(2:ℝ))
        linarith
      have he : (√(2:ℝ) • p 1) i = √(2:ℝ) * p 1 i := rfl
      rw [he,abs_of_pos (by positivity : 0 < √(2:ℝ) * p 1 i)] at hcoord
      linarith
    have hle := exitTime_le_of_outside_at (c:=.forward) (harmonicCylinder_open (isOpen_ball))
      (harmonicPole (0:Spatial n)) p (1:ℝ≥0) hout
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hpos := hA.trans_le (measure_mono hsub)
  intro hz
  rw [←harmonicMeasure_total isOpen_ball (0:Spatial n),hz] at hpos
  simp at hpos

/-- Suprema of actual first-exit measure dimensions; the parameterized
caloric class is instantiated by the independent analytic definition
of a domain regular outside a heat-polar set. -/
def harmonicDimension (n : ℕ) : ℝ≥0∞ :=
  sSup {d | ∃ D : Set (Spatial n),∃ x∈D,IsOpen D ∧
    harmonicMeasure D x≠0 ∧ d=upperMeasureDim (harmonicMeasure D x)}

def harmonicGap (n : ℕ) : ℝ := (n:ℝ)-(harmonicDimension n).toReal

theorem harmonicDimension_le {n : ℕ} :
    harmonicDimension n ≤ (n:ℝ≥0∞) := by
  apply sSup_le
  rintro d ⟨D,x,hx,hD,hμ,rfl⟩
  apply (upperMeasureDim_le_carrier _ MeasurableSet.univ (by simp)).trans
  rw [Real.dimH_univ_eq_finrank,finrank_euclideanSpace,Fintype.card_fin]

theorem harmonicDimension_ne_top {n : ℕ} : harmonicDimension n ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) harmonicDimension_le

#print axioms harmonicMeasure_apply
#print axioms harmonicMeasure_eq_spatial_pushforward
#print axioms harmonicMeasure_ball_nonzero
#print axioms harmonicDimension_le
end Caloric.Actual
