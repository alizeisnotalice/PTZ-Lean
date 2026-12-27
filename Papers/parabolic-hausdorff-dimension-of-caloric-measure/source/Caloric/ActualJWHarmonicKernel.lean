import Caloric.ActualJWHarmonicMonotone
import Caloric.ActualEllipticExitCore
/-! Reuse the independently checked true spatial Brownian
first-exit kernel from the analytic elliptic PWB package. The
literal nested stopped-Wiener identity is converted to the
ENNReal and real hitting-probability integrals used in the
two-circle excursion comparison. No independent new Markov
assumption or duplicate proof is introduced. Source-only new
adapters atop the checked 1005 kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory

theorem harmonicMeasure_eval_measurable {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D){E:Set (Spatial n)}(hE:MeasurableSet E):
    Measurable (fun x=>harmonicMeasure D x E):=by
  simp_rw [←ellipticKernel_eq hD]
  exact Kernel.measurable_coe _ hE

theorem harmonicMeasure_mass_le_one {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D)(x:Spatial n):harmonicMeasure D x univ≤1:=by
  rw [harmonicMeasure_total hD x]
  exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ

theorem harmonicMeasure_finite {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D)(x:Spatial n):IsFiniteMeasure (harmonicMeasure D x):=
  ⟨(harmonicMeasure_mass_le_one hD x).trans_lt ENNReal.one_lt_top⟩

theorem harmonicMeasure_apply_le_one {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D)(x:Spatial n)(E:Set (Spatial n)):
    harmonicMeasure D x E≤1:=
  (measure_mono (Set.subset_univ _)).trans (harmonicMeasure_mass_le_one hD x)

theorem harmonicMeasure_nested_lintegral {n:ℕ}{D U:Set (Spatial n)}
    (hD:IsOpen D)(hDc:Dᶜ.Nonempty)(hU:IsOpen U)(hDU:D⊆U)
    (x:Spatial n){E:Set (Spatial n)}(hE:MeasurableSet E):
    harmonicMeasure U x E=∫⁻y,harmonicMeasure U y E∂harmonicMeasure D x:=by
  have h:=congrArg (fun μ:Measure (Spatial n)=>μ E)
    (ellipticKernel_nested hD hU hDc hDU x)
  rw [Measure.bind_apply hE (Kernel.measurable _).aemeasurable] at h
  simp_rw [ellipticKernel_eq hU] at h
  exact h.symm

theorem harmonicMeasure_nested_integral {n:ℕ}{D U:Set (Spatial n)}
    (hD:IsOpen D)(hDc:Dᶜ.Nonempty)(hU:IsOpen U)(hDU:D⊆U)
    (x:Spatial n){E:Set (Spatial n)}(hE:MeasurableSet E):
    (harmonicMeasure U x E).toReal=
      ∫y,(harmonicMeasure U y E).toReal∂harmonicMeasure D x:=by
  have h:=congrArg ENNReal.toReal
    (harmonicMeasure_nested_lintegral hD hDc hU hDU x hE)
  rw [←integral_toReal (harmonicMeasure_eval_measurable hU hE).aemeasurable
    (ae_of_all _ fun y=>(harmonicMeasure_apply_le_one hU y E).trans_lt ENNReal.one_lt_top)] at h
  exact h

theorem harmonicMeasure_outside_dirac {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D){x:Spatial n}(hx:x∉D):
    harmonicMeasure D x=Measure.dirac x :=
  ellipticMeasure_outside_dirac hD hx

theorem harmonicMeasure_frontier_full {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D){x:Spatial n}(hx:x∈D):
    harmonicMeasure D x (frontier D)ᶜ=0:=
  ellipticMeasure_frontier_full hD hx

#print axioms harmonicMeasure_eval_measurable
#print axioms harmonicMeasure_nested_lintegral
#print axioms harmonicMeasure_nested_integral
#print axioms harmonicMeasure_outside_dirac
#print axioms harmonicMeasure_frontier_full
end Caloric.Actual
