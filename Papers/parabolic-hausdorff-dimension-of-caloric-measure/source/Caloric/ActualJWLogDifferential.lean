import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! Actual log kernel in the exterior of a compact set.  Jones–Wolff
Acta Math. 161 pp. 141–142 write exterior G as a logarithmic potential
plus its Robin constant.  The statements below derive the derivative
of that genuine Bochner potential and its integral bounds; the
identification with the domain's Green function is a separate step.
Source-only until the sole serial kernel replay. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real

section Hilbert
variable {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def jwExteriorLog (z a:X):ℝ:=Real.log ‖z-a‖

def jwLogDifferential (z a:X):X→L[ℝ]ℝ :=
  (‖z-a‖^2)⁻¹ • innerSL ℝ (z-a)

theorem jwExteriorLog_measurable (z:X):Measurable (jwExteriorLog z):=
  Real.measurable_log.comp (measurable_const.sub measurable_id).norm

theorem jwLogDifferential_measurable (z:X):Measurable (jwLogDifferential z):=by
  unfold jwLogDifferential
  exact (((measurable_const.sub measurable_id).norm.pow_const 2).inv).smul
    ((innerSL ℝ (E:=X)).continuous.measurable.comp (measurable_const.sub measurable_id))

theorem jwLogDifferential_apply (z a e:X):
    jwLogDifferential z a e=(inner ℝ (z-a) (e))/‖z-a‖^2:=by
  simp [jwLogDifferential,div_eq_mul_inv,mul_comm,inner_sub_left]

theorem jwLogDifferential_norm (z a:X)(hne:z≠a):
    ‖jwLogDifferential z a‖=1/‖z-a‖:=by
  have hpos:0<‖z-a‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [jwLogDifferential,norm_smul,Real.norm_of_nonneg (by positivity),innerSL_apply_norm]
  field_simp

theorem jwExteriorLog_hasFDerivAt {z a:X}(hne:z≠a):
    HasFDerivAt (fun w=>jwExteriorLog w a) (jwLogDifferential z a) z:=by
  have hN:‖z-a‖≠0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hsq:HasFDerivAt (fun w:X=>‖w-a‖^2) (2 • innerSL ℝ (z-a)) z:=by
    simpa using ((hasFDerivAt_id z).sub_const a).norm_sq
  have hlog:HasFDerivAt (fun w:X=>(1/2:ℝ)*Real.log (‖w-a‖^2))
      ((1/2:ℝ) • ((‖z-a‖^2)⁻¹ • (2 • innerSL ℝ (z-a)))) z:=
    (hsq.log (pow_ne_zero 2 hN)).const_mul (1/2:ℝ)
  have hfn:(fun w:X=>jwExteriorLog w a)=(fun w:X=>(1/2:ℝ)*Real.log (‖w-a‖^2)):=by
    funext w
    unfold jwExteriorLog
    rw [Real.log_pow]
    norm_num <;> ring
  have hD:jwLogDifferential z a=(1/2:ℝ) • ((‖z-a‖^2)⁻¹ • (2 • innerSL ℝ (z-a))) := by
    ext e
    simp [jwLogDifferential] <;> ring
  rw [hfn,hD]
  exact hlog

def jwExteriorPotential (μ:Measure X)(K:Set X)(z:X):ℝ :=
  ∫ a in K,jwExteriorLog z a∂μ

def jwExteriorPotentialDerivative (μ:Measure X)(K:Set X)(z:X):X→L[ℝ]ℝ :=
  ∫ a in K,jwLogDifferential z a∂μ

theorem jwExteriorLog_integrableOn (μ:Measure X)[IsFiniteMeasure μ]
    {K:Set X}(hK:IsCompact K){z:X}(hz:z∉K):
    IntegrableOn (jwExteriorLog z) K μ:=by
  have hN:ContinuousOn (fun a:X=>‖z-a‖) K:=(continuous_const.sub continuous_id).norm.continuousOn
  apply (hN.log (fun a ha=>norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (fun h=>hz (h.symm ▸ ha))))).integrableOn_compact hK

theorem jwLogDifferential_integrableOn (μ:Measure X)[IsFiniteMeasure μ]
    {K:Set X}(hK:IsCompact K){z:X}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖):
    IntegrableOn (jwLogDifferential z) K μ:=by
  apply Integrable.of_bound (jwLogDifferential_measurable z).aestronglyMeasurable (1/δ)
  filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
  have hpos:=hδ.trans_le (hSep a ha)
  rw [jwLogDifferential_norm z a (sub_ne_zero.mp (norm_pos_iff.mp hpos))]
  exact one_div_le_one_div_of_le hδ (hSep a ha)

/-- Differentiation under the actual compact-set Bochner integral,
with a common neighbourhood where the singularities are excluded.
The logarithm has not been replaced by a mollified density. -/
theorem jwExteriorPotential_hasFDerivAt (μ:Measure X)[IsFiniteMeasure μ]
    {K:Set X}(hK:IsCompact K){z:X}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖):
    HasFDerivAt (jwExteriorPotential μ K) (jwExteriorPotentialDerivative μ K z) z:=by
  let s:=ball z (δ/2)
  have hsep' (a:X)(ha:a∈K)(w:X)(hw:w∈s):δ/2≤‖w-a‖:=by
    have ht:‖z-a‖≤‖z-w‖+‖w-a‖:=by rw [←sub_add_sub_cancel z w a];exact norm_add_le _ _
    have hD:‖z-w‖<δ/2:=by
      change dist w z<δ/2 at hw
      rwa [dist_eq_norm,norm_sub_rev] at hw
    linarith [hSep a ha]
  have hz:z∉K:=by
    intro hz
    have h:=hSep z hz
    simp at h
    exact (not_le_of_gt hδ) h
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ:=μ.restrict K) (s:=s) (bound:=fun _=>1/(δ/2))
    (F:=fun w a=>jwExteriorLog w a) (F':=fun w a=>jwLogDifferential w a)
    (ball_mem_nhds z (half_pos hδ))
  · exact Eventually.of_forall fun w=>(jwExteriorLog_measurable w).aestronglyMeasurable
  · exact jwExteriorLog_integrableOn μ hK hz
  · exact (jwLogDifferential_measurable z).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with a ha w hw
    have hp:0<‖w-a‖:=(half_pos hδ).trans_le (hsep' a ha w hw)
    rw [jwLogDifferential_norm w a (sub_ne_zero.mp (norm_pos_iff.mp hp))]
    exact one_div_le_one_div_of_le (half_pos hδ) (hsep' a ha w hw)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem hK.measurableSet] with a ha w hw
    exact jwExteriorLog_hasFDerivAt (sub_ne_zero.mp
      (norm_pos_iff.mp ((half_pos hδ).trans_le (hsep' a ha w hw))))

theorem jwExteriorPotentialDerivative_apply (μ:Measure X)[IsFiniteMeasure μ]
    {K:Set X}(hK:IsCompact K){z:X}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖)(e:X):
    jwExteriorPotentialDerivative μ K z e=∫ a in K,(inner ℝ (z-a) (e))/‖z-a‖^2∂μ:=by
  unfold jwExteriorPotentialDerivative
  rw [ContinuousLinearMap.integral_apply (jwLogDifferential_integrableOn μ hK hδ hSep)]
  exact integral_congr_ae (ae_of_all _ fun a=>jwLogDifferential_apply z a e)

theorem jwExteriorPotentialDerivative_norm_le (μ:Measure X)[IsFiniteMeasure μ]
    {K:Set X}(hK:IsCompact K){z:X}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖):
    ‖jwExteriorPotentialDerivative μ K z‖≤∫ a in K,1/‖z-a‖∂μ:=by
  unfold jwExteriorPotentialDerivative
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
  exact jwLogDifferential_norm z a (sub_ne_zero.mp (norm_pos_iff.mp (hδ.trans_le (hSep a ha))))

end Hilbert
end Caloric.Actual
