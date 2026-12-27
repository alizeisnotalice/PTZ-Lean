import Caloric.ActualPairFamilySectionIntegrand

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 500000
variable {W:Type*}[MeasurableSpace W]

theorem pairFamilyConditional_sectionMeasurable (origin dest:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f)(E:Set ℝ)(hE:MeasurableSet E):
    Measurable (fun v:W×RenewalPhase=>pairFamilyConditional origin dest f v E):=by
  let F:=pairFamilySectionIntegrand origin dest f (E.indicator (1:ℝ→ℝ≥0∞))
  have hF:Measurable F:=pairFamilySectionIntegrand_measurable origin dest hf (measurable_const.indicator hE)
  have hEq:(fun v:W×RenewalPhase=>pairFamilyConditional origin dest f v E)=
      (fun v=>∫⁻z,F (v,z)∂(volume.prod (wienerMeasure 1))):=
    funext (pairFamilySection_eval_formula origin dest hf E hE)
  rw [hEq]
  exact hF.lintegral_prod_right'

end Caloric.Actual
