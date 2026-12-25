import R248.ActualClassicalKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A direct positive-column calculation replacing the two scale changes
in the manuscript's interval Hardy argument. The actual two-variable
kernel is integrated in time by Gamma(2), then in the exterior distance.
Its column mass is bounded independently of the source distance. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2500000

def hardyShape (u:ℝ):ℝ:=Real.sqrt u/(1+u)^2

theorem hardyShape_nonneg (u:ℝ):0≤hardyShape u:=by unfold hardyShape;positivity

theorem hardyShape_integrable:IntegrableOn hardyShape (Ioi 0):=by
  rw [←Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  constructor
  · apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    have H:ContinuousOn hardyShape (Icc (0:ℝ) 1):=by
      unfold hardyShape
      exact continuous_sqrt.continuousOn.div (by fun_prop) (fun u hu=>by have := hu.1;positivity)
    exact H.integrableOn_compact isCompact_Icc
  · apply (integrableOn_Ioi_rpow_of_lt (a:=-3/2) (by norm_num) (by norm_num : (0:ℝ)<1)).mono'
      ((continuous_sqrt.measurable.div (by fun_prop)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0:0<u:=lt_trans zero_lt_one hu
    change ‖hardyShape u‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (hardyShape_nonneg _)]
    unfold hardyShape
    calc
      _≤Real.sqrt u/u^2:=div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (sq_pos_of_pos hu0) (by nlinarith)
      _=u^(-3/2:ℝ):=by
        rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_sub hu0]
        congr 1
        ring

theorem hardyShape_integral_le:∫ u in Ioi 0,hardyShape u≤3:=by
  rw [←Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),setIntegral_union
    (show Disjoint (Ioc (0:ℝ) 1) (Ioi 1) from Set.disjoint_left.mpr fun u hu hv=>not_lt_of_ge hu.2 hv) measurableSet_Ioi
    (hardyShape_integrable.mono_set Ioc_subset_Ioi_self)
    (hardyShape_integrable.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hlow:∫ u in Ioc (0:ℝ) 1,hardyShape u≤1:=by
    calc
      _≤∫ _ in Ioc (0:ℝ) 1,(1:ℝ):=by
        apply setIntegral_mono_on (hardyShape_integrable.mono_set Ioc_subset_Ioi_self) (by
          exact integrableOn_const ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne) measurableSet_Ioc
        intro u hu
        unfold hardyShape
        apply (div_le_iff₀ (sq_pos_of_pos (by linarith [hu.1]))).mpr
        have H:Real.sqrt u≤1:=by simpa using Real.sqrt_le_sqrt hu.2
        nlinarith [hu.1]
      _=_:=by rw [integral_const];simp [measureReal_def,volume_Ioc]
  have hhi:∫ u in Ioi (1:ℝ),hardyShape u≤2:=by
    calc
      _≤∫ u in Ioi (1:ℝ),u^(-3/2:ℝ):=by
        apply setIntegral_mono_on (hardyShape_integrable.mono_set (Ioi_subset_Ioi zero_le_one))
          (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) measurableSet_Ioi
        intro u hu
        have hu0:0<u:=lt_trans zero_lt_one hu
        unfold hardyShape
        calc
          _≤Real.sqrt u/u^2:=div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (sq_pos_of_pos hu0) (by nlinarith)
          _=u^(-3/2:ℝ):=by rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_sub hu0];congr 1;ring
      _=_:=by rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one];norm_num
  linarith

def hardyA (z a:ℝ):ℝ:=Real.sqrt a*Real.sqrt z/(a+z)^2

theorem hardyA_scaled {z a:ℝ} (hz:0<z) (ha:0<a):
    hardyA z a=z⁻¹*hardyShape (z⁻¹*a):=by
  unfold hardyA hardyShape
  rw [Real.sqrt_mul (inv_nonneg.mpr hz.le),Real.sqrt_inv]
  have hs:0<Real.sqrt z:=Real.sqrt_pos.mpr hz
  have hsz:Real.sqrt z^2=z:=Real.sq_sqrt hz.le
  field_simp [hz.ne',hs.ne',show a+z≠0 by positivity]
  linear_combination (Real.sqrt a*z*(a+z)^2)*hsz

theorem hardyA_integrable {z:ℝ} (hz:0<z):IntegrableOn (hardyA z) (Ioi 0):=by
  have H:IntegrableOn (fun a=>hardyShape (z⁻¹*a)) (Ioi 0):=
    (integrableOn_Ioi_comp_mul_left_iff hardyShape 0 (inv_pos.mpr hz)).mpr (by simpa using hardyShape_integrable)
  exact (integrableOn_congr_fun (fun a ha=>(hardyA_scaled hz ha).symm) measurableSet_Ioi).mp (H.const_mul _)

theorem hardyA_integral_le {z:ℝ} (hz:0<z):∫ a in Ioi 0,hardyA z a≤3:=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun a ha=>hardyA_scaled hz ha),integral_const_mul,
    integral_comp_mul_left_Ioi hardyShape 0 (inv_pos.mpr hz)]
  simp only [mul_zero,inv_inv,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hz.ne',one_mul]
  exact hardyShape_integral_le

def hardyColumn (z a t:ℝ):ℝ:=a^2*Real.sqrt a*Real.sqrt z *
  inverseGammaClock 2 (a*(a+z)/4) t

theorem hardyColumn_measurable (z:ℝ):Measurable (fun p:ℝ×ℝ=>hardyColumn z p.1 p.2):=by
  unfold hardyColumn inverseGammaClock
  fun_prop

theorem hardyColumn_nonneg {z a t:ℝ} (ha:0≤a) (ht:0≤t):0≤hardyColumn z a t:=by
  unfold hardyColumn inverseGammaClock;positivity

theorem hardyColumn_time_integrable {z a:ℝ} (hz:0<z) (ha:0<a):
    IntegrableOn (hardyColumn z a) (Ioi 0):=
  (inverseGamma_integrable (a:=2) (by norm_num) (by positivity)).const_mul _

theorem hardyColumn_time_integral {z a:ℝ} (hz:0<z) (ha:0<a):
    ∫ t in Ioi 0,hardyColumn z a t=16*hardyA z a:=by
  unfold hardyColumn hardyA
  rw [integral_const_mul,inverseGamma_integral (a:=2) (by norm_num) (by positivity),show Real.Gamma 2=1 by rw [show (2:ℝ)=1+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one,mul_one]]
  norm_num
  field_simp [ha.ne',show a+z≠0 by positivity]
  ring

theorem hardyColumn_prod_integrable {z:ℝ} (hz:0<z):
    Integrable (fun p:ℝ×ℝ=>hardyColumn z p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))):=by
  apply (integrable_prod_iff (hardyColumn_measurable z).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact hardyColumn_time_integrable hz ha
  · apply ((hardyA_integrable hz).const_mul 16).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [←hardyColumn_time_integral hz ha]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (abs_of_nonneg (hardyColumn_nonneg (le_of_lt ha) (le_of_lt ht))).symm

theorem hardyColumn_integral_le {z:ℝ} (hz:0<z):
    ∫ a in Ioi 0,∫ t in Ioi 0,hardyColumn z a t≤48:=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun a ha=>hardyColumn_time_integral hz ha),integral_const_mul]
  linarith [hardyA_integral_le hz]

end
end R248.Actual
