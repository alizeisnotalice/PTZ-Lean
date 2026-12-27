import Caloric.ActualHarmonicExit
import Caloric.ActualIntervalExitLaw

/-! The genuine harmonic first-exit law of every bounded open spatial
domain is a probability measure. Project a true n-dimensional Wiener
path to any one coordinate. A bounded domain is contained in a finite
open slab, and the previously established actual bounded-interval
exit theorem proves exit from that slab almost surely. This proves the
probability property needed before the analytic harmonic-Perron
identification, without assuming planar Brownian recurrence.
Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric

def jwLiftRealPath (p : RealPath) : SpatialPath 1 :=
  pathFromCoords fun (_ : Fin 1)=>p

def jwLiftRealPoint (x : ℝ) : Spatial 1 :=
  WithLp.toLp 2 (fun (_ : Fin 1)=>x)

@[simp] theorem jwLiftRealPath_apply (p : RealPath) (t : ℝ≥0) (i : Fin 1) :
    jwLiftRealPath p t i=p t := rfl

@[simp] theorem jwLiftRealPoint_apply (x : ℝ) (i : Fin 1) :
    jwLiftRealPoint x i=x := rfl

theorem jwLiftRealPath_measurable : Measurable jwLiftRealPath :=
  pathFromCoords_measurable.comp (measurable_pi_iff.mpr (fun _=>measurable_id))

theorem jwLiftRealPath_scalarPath_id :
    jwLiftRealPath ∘ scalarPath (0:Fin 1)=id := by
  funext p
  ext t j
  have hj : j=0 := Subsingleton.elim _ _
  subst j
  rfl

theorem jwLiftRealPath_wiener :
    Measure.map jwLiftRealPath realWienerMeasure=wienerMeasure 1 := by
  rw [←scalarPath_wiener_map 1 (0:Fin 1),
      Measure.map_map jwLiftRealPath_measurable (scalarPath_measurable _),
      jwLiftRealPath_scalarPath_id,Measure.map_id]

theorem jwCoordinatePath_wiener {n : ℕ} (i : Fin n) :
    Measure.map (jwLiftRealPath ∘ scalarPath i) (wienerMeasure n)=wienerMeasure 1 := by
  rw [←Measure.map_map jwLiftRealPath_measurable (scalarPath_measurable _),
    scalarPath_wiener_map,jwLiftRealPath_wiener]

theorem harmonic_exit_finite_of_bounded {n : ℕ} (hn : 0<n)
    {D : Set (Spatial n)} (hD : IsOpen D) (hBound : Bornology.IsBounded D)
    {x : Spatial n} (hx : x∈D) :
    ∀ᵐ p ∂wienerMeasure n,harmonicExitTime D x p≠∞ := by
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨R,hR,hB⟩ := hBound.exists_pos_norm_lt
  have hcoord (y : Spatial n) (hy : y∈D) : y i∈Ioo (-R) R := by
    have hN : |y i|≤‖y‖ := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p:=2) y i)
    exact abs_lt.mp (hN.trans_lt (hB y hy))
  let z : SpaceTime 1 := harmonicPole (jwLiftRealPoint (x i))
  have hz : z∈intervalDomain (-R) R := by
    change x i∈Ioo (-R) R
    exact hcoord x hx
  let F : SpatialPath n→SpatialPath 1 := jwLiftRealPath ∘ scalarPath i
  have hF : Measurable F := jwLiftRealPath_measurable.comp (scalarPath_measurable i)
  have hLaw : Measure.map F (wienerMeasure n)=wienerMeasure 1 :=
    jwCoordinatePath_wiener i
  have hSet : MeasurableSet {q:SpatialPath 1 |
      exitTime .forward (intervalDomain (-R) R) z q≠∞} :=
    (finiteExitSet_measurable (intervalDomain_open _ _) z)
  have hFin := actual_interval_exit_finite hz
  rw [←hLaw] at hFin
  have hAE := (ae_map_iff hF.aemeasurable hSet).mp hFin
  filter_upwards [hAE] with p hp
  let t := (exitTime .forward (intervalDomain (-R) R) z (F p)).toNNReal
  have hOut := (exitTime_isLeast (intervalDomain_open (-R) R) hp).1
  intro hInf
  have hIn := harmonic_before_exit hD (p:=p) (x:=x)
      (u:=t) (by rw [hInf];exact ENNReal.coe_lt_top)
  have hi := hcoord _ hIn
  apply hOut
  change (trajectory .forward z (F p) t).1 0∈Ioo (-R) R
  change x i+√(2:ℝ)*p t i∈Ioo (-R) R at hi
  simpa [z,F,trajectory,harmonicPole] using hi

theorem harmonicMeasure_probability_of_bounded {n : ℕ} (hn : 0<n)
    {D : Set (Spatial n)} (hD : IsOpen D) (hBound : Bornology.IsBounded D)
    {x : Spatial n} (hx : x∈D) :
    IsProbabilityMeasure (harmonicMeasure D x) := by
  constructor
  rw [harmonicMeasure_total hD x]
  exact (mem_ae_iff_prob_eq_one (finiteExitSet_measurable (harmonicCylinder_open hD) (harmonicPole x))).mp
    (harmonic_exit_finite_of_bounded hn hD hBound hx)

#print axioms jwCoordinatePath_wiener
#print axioms harmonic_exit_finite_of_bounded
#print axioms harmonicMeasure_probability_of_bounded
end Caloric.Actual
