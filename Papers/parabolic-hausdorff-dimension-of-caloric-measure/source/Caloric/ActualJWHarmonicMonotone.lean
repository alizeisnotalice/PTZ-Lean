import Caloric.ActualHarmonicExit
/-! Genuine Brownian first-exit comparison under domain enlargement.
For the part of the old boundary that remains exterior in the
enlarged domain, every path that exits the old domain there has
exactly the same finite first exit in the enlarged domain. This
gives the monotonicity used in periodic decomposition and deletion.
It does not claim the analytic disk replacement comparison nor
the pole-at-infinity equilibrium identification. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set MeasureTheory

theorem harmonic_exit_time_monotone {n:ℕ}{D U:Set (Spatial n)}
    (hD:IsOpen D)(hU:IsOpen U)(hDU:D⊆U)
    (x:Spatial n)(p:SpatialPath n):
    harmonicExitTime D x p≤harmonicExitTime U x p:=by
  by_cases hfin:harmonicExitTime U x p=∞
  · simp [hfin]
  · let τ:ℝ≥0:=(harmonicExitTime U x p).toNNReal
    have hout:trajectory .forward (harmonicPole x) p τ∉harmonicCylinder D:=by
      intro h
      exact harmonic_exit_outside hU hfin (hDU h)
    have h:=exitTime_le_of_outside_at (c:=.forward)
      (harmonicCylinder_open hD) (harmonicPole x) p τ hout
    exact h.trans_eq (ENNReal.coe_toNNReal hfin)

theorem harmonic_exit_unchanged_of_surviving_boundary {n:ℕ}{D U:Set (Spatial n)}
    (hD:IsOpen D)(hU:IsOpen U)(hDU:D⊆U)
    (x:Spatial n)(p:SpatialPath n)
    (hfin:harmonicExitTime D x p≠∞)
    (hout:harmonicExitPoint D x p∉U):
    harmonicExitTime U x p=harmonicExitTime D x p∧
      harmonicExitPoint U x p=harmonicExitPoint D x p:=by
  let τ:ℝ≥0:=(harmonicExitTime D x p).toNNReal
  have hOutside:trajectory .forward (harmonicPole x) p τ∉harmonicCylinder U:=hout
  have h:=exitTime_le_of_outside_at (c:=.forward)
    (harmonicCylinder_open hU) (harmonicPole x) p τ hOutside
  have he:harmonicExitTime U x p=harmonicExitTime D x p:=le_antisymm
    (h.trans_eq (ENNReal.coe_toNNReal hfin))
    (harmonic_exit_time_monotone hD hU hDU x p)
  exact ⟨he,by rw [harmonicExitPoint_formula,harmonicExitPoint_formula,he]⟩

/-- Actual local Borel-measure monotonicity on the surviving
boundary. Applies to all real finite poles, including unbounded
exterior domains without any assumed recurrence. -/
theorem harmonicMeasure_surviving_boundary_mono {n:ℕ}{D U:Set (Spatial n)}
    (hD:IsOpen D)(hU:IsOpen U)(hDU:D⊆U)
    (x:Spatial n){E:Set (Spatial n)}(hE:MeasurableSet E)(hEU:E⊆Uᶜ):
    harmonicMeasure D x E≤harmonicMeasure U x E:=by
  rw [harmonicMeasure_apply hD x hE,harmonicMeasure_apply hU x hE]
  apply measure_mono
  intro p hp
  obtain ⟨he,hfin⟩:=hp
  have h:=harmonic_exit_unchanged_of_surviving_boundary hD hU hDU x p hfin (hEU he)
  exact ⟨by rwa [mem_preimage,h.2],by rwa [mem_setOf_eq,h.1]⟩

/-- For two actual compact obstacles K'⊆K, the harmonic measure of
any surviving Borel part is increased by removing the rest. -/
theorem harmonicMeasure_obstacle_deletion_mono {n:ℕ}{K K':Set (Spatial n)}
    (hK:IsClosed K)(hK':IsClosed K')(hKK:K'⊆K)
    (x:Spatial n){E:Set (Spatial n)}(hE:MeasurableSet E)(hEK:E⊆K'):
    harmonicMeasure Kᶜ x E≤harmonicMeasure K'ᶜ x E:=by
  apply harmonicMeasure_surviving_boundary_mono hK.isOpen_compl hK'.isOpen_compl
    (compl_subset_compl.mpr hKK) x hE
  simpa using hEK

#print axioms harmonic_exit_time_monotone
#print axioms harmonic_exit_unchanged_of_surviving_boundary
#print axioms harmonicMeasure_surviving_boundary_mono
#print axioms harmonicMeasure_obstacle_deletion_mono
end Caloric.Actual
