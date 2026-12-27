import Caloric.ActualDisplacedFirstMoment
import Caloric.ActualFreeReturnTail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Genuine L1 derivative and variable-shift envelope of the physical
one-dimensional Gaussian. This proves the source Lemma8 common-gap
translation cost uniformly for different shifts on disjoint gaps;
individual constant-shift TV estimates alone would not suffice. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral

def releaseGaussianDerivative (h z:ℝ):ℝ:=-(z/(2*h))*releaseGaussian h z

lemma actual_releaseGaussian_hasDerivAt {h:ℝ}(hh:0<h)(z:ℝ):
    HasDerivAt (releaseGaussian h) (releaseGaussianDerivative h z) z := by
  have hD:HasDerivAt (fun t:ℝ=>-(t^2)/(4*h)) (-(2*z)/(4*h)) z:=by
    convert ((hasDerivAt_pow 2 z).neg.div_const (4*h)) using 1
    norm_num
  have hDeriv:=hD.exp.const_mul ((√(4*π*h))⁻¹)
  have he:(√(4*π*h))⁻¹*(exp (-(z^2)/(4*h))*(-(2*z)/(4*h)))=releaseGaussianDerivative h z:=by
    unfold releaseGaussianDerivative releaseGaussian
    ring
  rw [he] at hDeriv
  exact hDeriv

lemma actual_releaseGaussian_derivative_abs {h:ℝ}(hh:0<h)(z:ℝ):
    |releaseGaussianDerivative h z|=|z|/(2*h)*releaseGaussian h z := by
  unfold releaseGaussianDerivative
  rw [abs_mul,abs_neg,abs_div,abs_of_pos (by positivity :0<2*h),abs_of_nonneg (releaseGaussian_nonneg _ _)]

lemma actual_releaseGaussian_abs_weight_integrable {h:ℝ≥0}(hh:0<h):
    Integrable (fun z:ℝ=>|z| * releaseGaussian (h:ℝ) z) volume := by
  have hG:Integrable (fun z:ℝ=>|z|) (gaussianReal 0 (2*h)):=
    ((memLp_id_gaussianReal (μ:=0) (v:=2*h) (p:=1)).integrable le_rfl).abs
  rw [gaussianReal_of_var_ne_zero 0 (by positivity : (2*h:ℝ≥0)≠0)] at hG
  have hI:Integrable (fun z:ℝ=>(gaussianPDF 0 (2*h) z).toReal • |z|) volume :=
    (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _) (ae_of_all _ fun _=>gaussianPDF_lt_top)).mp hG
  apply hI.congr
  refine ae_of_all _ fun z=>?_
  change (gaussianPDF 0 (2*h) z).toReal • |z|=|z| * releaseGaussian (h:ℝ) z
  rw [gaussianPDF_def]
  change (ENNReal.ofReal (gaussianPDFReal 0 (2*h) z)).toReal • |z|=_
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),←releaseGaussian_actual_pdf hh z,smul_eq_mul,mul_comm]

lemma actual_releaseGaussian_abs_weight_integral {h:ℝ≥0}(hh:0<h):
    (∫ z:ℝ,|z| * releaseGaussian (h:ℝ) z)=2*√(h:ℝ)/√π := by
  have hMean:=actual_centered_gaussian_abs_mean hh
  rw [gaussianReal_of_var_ne_zero 0 (by positivity : (2*h:ℝ≥0)≠0),
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _) (ae_of_all _ fun _=>gaussianPDF_lt_top)] at hMean
  convert hMean using 1
  apply MeasureTheory.integral_congr_ae;refine ae_of_all _ fun z=>?_
  symm
  change (gaussianPDF 0 (2*h) z).toReal • |z|=|z| * releaseGaussian (h:ℝ) z
  rw [gaussianPDF_def]
  change (ENNReal.ofReal (gaussianPDFReal 0 (2*h) z)).toReal • |z|=_
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),←releaseGaussian_actual_pdf hh z,smul_eq_mul,mul_comm]

lemma actual_releaseGaussian_derivative_integrable {h:ℝ≥0}(hh:0<h):
    Integrable (fun z=>|releaseGaussianDerivative (h:ℝ) z|) := by
  simp_rw [actual_releaseGaussian_derivative_abs (show (0:ℝ)<h from hh)]
  have hEq(z:ℝ): |z|/(2*(h:ℝ))*releaseGaussian (h:ℝ) z=(|z| * releaseGaussian (h:ℝ) z)/(2*(h:ℝ)):=by ring
  simp_rw [hEq]
  exact (actual_releaseGaussian_abs_weight_integrable hh).div_const _

/-- Exactly the original derivative L1 constant (π h)^(-1/2). -/
theorem actual_releaseGaussian_derivative_L1 {h:ℝ≥0}(hh:0<h):
    (∫z:ℝ,|releaseGaussianDerivative (h:ℝ) z|)=1/√(π*(h:ℝ)) := by
  simp_rw [actual_releaseGaussian_derivative_abs (show (0:ℝ)<h from hh)]
  have he(z:ℝ):|z|/(2*(h:ℝ))*releaseGaussian (h:ℝ) z=(|z| * releaseGaussian (h:ℝ) z)/(2*(h:ℝ)):=by ring
  simp_rw [he]
  rw [MeasureTheory.integral_div,actual_releaseGaussian_abs_weight_integral hh,sqrt_mul pi_pos.le]
  have hp:0<(h:ℝ):=hh
  field_simp [hp.ne',ne_of_gt (sqrt_pos.2 hp),ne_of_gt (sqrt_pos.2 pi_pos)]
  nlinarith [sq_sqrt hp.le]

def releaseGaussianShiftEnvelope (h a y:ℝ):ℝ≥0∞:=
  ∫⁻t in Icc (-a) a,ENNReal.ofReal |releaseGaussianDerivative h (y+t)|

lemma actual_Gaussian_shift_envelope {h:ℝ≥0}(hh:0<h){a:ℝ}(ha:0≤a)
    (y d:ℝ)(hd:|d|≤a):
    ENNReal.ofReal |releaseGaussian (h:ℝ) (y+d)-releaseGaussian (h:ℝ) y|≤releaseGaussianShiftEnvelope (h:ℝ) a y := by
  let F(t:ℝ):=releaseGaussian (h:ℝ) (y+t)
  let D(t:ℝ):=releaseGaussianDerivative (h:ℝ) (y+t)
  have hDer(t:ℝ):HasDerivAt F (D t) t:=by
    have hU:HasDerivAt (fun u:ℝ=>y+u) 1 t:=(hasDerivAt_id t).const_add y
    convert (actual_releaseGaussian_hasDerivAt (show (0:ℝ)<h from hh) (y+t)).comp t hU using 1 <;> simp [F,D,Function.comp_def]
  have hDc:Continuous D:=by unfold D releaseGaussianDerivative releaseGaussian;fun_prop
  have hI:IntervalIntegrable D volume 0 d:=hDc.intervalIntegrable _ _
  have hFTC:(∫ t in 0..d,D t)=F d-F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hDer t) hI
  have h1:|F d-F 0|≤∫t in uIoc 0 d,|D t|:=by
    rw [←hFTC,←Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans_eq (by simp only [Real.norm_eq_abs])
  have hSub:uIoc (0:ℝ) d⊆Icc (-a) a := by
    intro t ht
    have hd':-a≤d∧d≤a:=abs_le.mp hd
    exact ⟨(le_min (by linarith) hd'.1).trans ht.1.le,ht.2.trans (max_le ha hd'.2)⟩
  have hInt:IntegrableOn (fun t=>|D t|) (Icc (-a) a):=hDc.abs.continuousOn.integrableOn_Icc
  have hBound:(∫t in uIoc 0 d,|D t|)≤∫t in Icc (-a) a,|D t| :=
    setIntegral_mono_set hInt (ae_of_all _ fun t=>abs_nonneg _) (ae_of_all _ hSub)
  have h3:ENNReal.ofReal |F d-F 0|≤∫⁻t in Icc (-a) a,ENNReal.ofReal |D t| := by
    rw [←ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun t=>abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h1.trans hBound)
  simpa only [F,D,add_zero,releaseGaussianShiftEnvelope] using h3

/-- Integrated uniform variable-shift envelope: no requirement that
the displacement is the same on all disjoint aligned gaps. -/
theorem actual_Gaussian_shift_envelope_lintegral {h:ℝ≥0}(hh:0<h){a:ℝ}(ha:0≤a):
    (∫⁻y,releaseGaussianShiftEnvelope (h:ℝ) a y)≤ENNReal.ofReal (2*a/√(π*(h:ℝ))) := by
  let F(z:ℝ):=ENNReal.ofReal |releaseGaussianDerivative (h:ℝ) z|
  have hF:Measurable F:=ENNReal.measurable_ofReal.comp (by unfold releaseGaussianDerivative releaseGaussian;fun_prop)
  let μ:=volume.restrict (Icc (-a) a)
  have hM:Measurable (fun z:ℝ×ℝ=>F (z.1+z.2)):=hF.comp (measurable_fst.add measurable_snd)
  unfold releaseGaussianShiftEnvelope
  change (∫⁻y,∫⁻t,F (y+t)∂μ)≤_
  rw [lintegral_lintegral_swap hM.aemeasurable]
  have he(t:ℝ):(∫⁻y,F (y+t))=ENNReal.ofReal (1/√(π*(h:ℝ))) := by
    have hP:=measurePreserving_add_right (volume:Measure ℝ) t
    rw [←lintegral_map hF hP.measurable,hP.map_eq]
    unfold F
    rw [←ofReal_integral_eq_lintegral_ofReal (actual_releaseGaussian_derivative_integrable hh) (ae_of_all _ fun z=>abs_nonneg _),
      actual_releaseGaussian_derivative_L1 hh]
  simp_rw [he]
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,show a- -a=2*a by ring,
    ←ENNReal.ofReal_mul (by positivity :0≤1/√(π*(h:ℝ)))]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

end Caloric.Actual
