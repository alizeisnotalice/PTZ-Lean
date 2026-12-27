import Caloric.ActualRayLaplace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory

/-- Exact Laplace transform of the genuine actual first hitting
time law, not merely an integral against a postulated density. -/
theorem actual_ray_Laplace {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (i : Fin n) {b H : ℝ} (hb : 0<b) (hH : 0<H) :
    (∫ t,exp (-t/H^2) ∂rayHitTimeLaw P i b)=exp (-b/H) := by
  have hm : Measurable (fun t=>ENNReal.ofReal (rayDensity b t)) :=
    ENNReal.measurable_ofReal.comp (rayDensity_measurable b)
  rw [actual_ray_hitting_density hP i hb,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (rayDensity_nonneg hb.le _),smul_eq_mul]
  have hEq : (∫ t,rayDensity b t*exp (-t/H^2))=
      ∫ t in Ioi 0,rayDensity b t*exp (-t/H^2) := by
    symm
    rw [←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    by_cases ht:t∈Ioi (0:ℝ)
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      simp [rayDensity,show ¬0<t from ht]
  rw [hEq,rayDensityLaplace_integral hb hH]

end Caloric.Actual
