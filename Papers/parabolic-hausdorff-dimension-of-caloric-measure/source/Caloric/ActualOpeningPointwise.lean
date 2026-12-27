import Caloric.ActualOpeningSpectrum
import Caloric.ActualOpeningScalar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Actual opening-dependent loss: joint measurable on physical
space-time × opening parameter, true f≤(n+1)L at the threshold,
and the literal source-subtracted pointwise integral. Draft. -/
set_option maxHeartbeats 800000
noncomputable section
open scoped Topology MeasureTheory ENNReal InnerProductSpace
namespace Caloric.Actual
open Set Real MeasureTheory Filter Metric Function Matrix intervalIntegral

theorem HessianMatrix_continuous {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (HessianMatrix v) := by
  apply continuous_matrix
  intro i j
  simp_rw [HessianMatrix_apply]
  exact ((spatialHessian_continuous hv).clm_apply continuous_const).inner continuous_const

def contactJacobianModel {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) (a : ℝ) :=
  (1+timeDerivative v z/(max 1 a))*(contactSpatialBlock v (max 1 a) z).det

theorem contactJacobianModel_continuous {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) :
    Continuous (fun w : OrdinaryST n×ℝ=>contactJacobianModel v w.1 w.2) := by
  have hA : Continuous (fun w : OrdinaryST n×ℝ=>max 1 w.2) :=
    continuous_const.max continuous_snd
  have hA0 (w : OrdinaryST n×ℝ) : max 1 w.2≠0 :=
    ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  have hInv := hA.inv₀ hA0
  have hC : Continuous (fun w : OrdinaryST n×ℝ=>contactSpatialBlock v (max 1 w.2) w.1) := by
    unfold contactSpatialBlock
    exact continuous_const.sub (hInv.smul ((HessianMatrix_continuous hv).comp continuous_fst))
  have ht := (timeDerivative_continuous hv).comp (show Continuous (fun w : OrdinaryST n×ℝ=>w.1) from continuous_fst)
  unfold contactJacobianModel
  exact (continuous_const.add (ht.div hA hA0)).mul hC.matrix_det

def contactOpeningLoss {n : ℕ} (v : OrdinaryST n→ℝ) (a0 : ℝ)
    (z : OrdinaryST n) (a : ℝ) :=
  1-({w : OrdinaryST n×ℝ | contactOpening v a0 w.1≤w.2}.indicator
    (fun w=>contactJacobianModel v w.1 w.2) (z,a))

theorem contactOpeningLoss_measurable {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hV : ∀ z,0<v z) (a0 : ℝ) :
    Measurable (Function.uncurry (contactOpeningLoss v a0)) := by
  have hClosed : IsClosed {w : OrdinaryST n×ℝ | contactOpening v a0 w.1≤w.2} :=
    isClosed_le ((contactOpening_continuous hv hV a0).comp continuous_fst) continuous_snd
  exact measurable_const.sub ((contactJacobianModel_continuous hv).measurable.indicator hClosed.measurableSet)

theorem contactOpeningLoss_eq {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hV : ∀ z,0<v z) {a0 a : ℝ} (ha0 : 1≤a0) (ha : a0≤a)
    (z : OrdinaryST n) :
    contactOpeningLoss v a0 z a=contactLoss v a0 a z := by
  have ha1 := ha0.trans ha
  have ha' : 0<a := zero_lt_one.trans_le ha1
  by_cases hc:contactAdmissible v a0 a z
  · have hL : contactOpening v a0 z≤a := (contactOpening_le_iff ha0 (hV z)).mpr hc
    unfold contactOpeningLoss contactLoss
    rw [indicator_of_mem (show (z,a)∈{w : OrdinaryST n×ℝ | contactOpening v a0 w.1≤w.2} from hL),
      indicator_of_mem hc,actual_contactJacobian_eq hv ha'.ne']
    simp [contactJacobianModel,max_eq_right ha1]
  · have hL : ¬contactOpening v a0 z≤a := fun h=>hc ((contactOpening_le_iff ha0 (hV z)).mp h)
    unfold contactOpeningLoss contactLoss
    rw [indicator_of_notMem (show (z,a)∉{w : OrdinaryST n×ℝ | contactOpening v a0 w.1≤w.2} from hL),
      indicator_of_notMem hc]

theorem contactOpening_defect_cap {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hV : ∀ z,0<v z) {a0 : ℝ} (ha0 : 1≤a0)
    (z : OrdinaryST n) : physDefect v z≤((n+1:ℕ):ℝ)*contactOpening v a0 z := by
  let L := contactOpening v a0 z
  have ha1 : 1≤L := ha0.trans (contactOpening_ge v a0 z)
  have ha' : 0<L := zero_lt_one.trans_le ha1
  have had := (contactOpening_le_iff ha0 (hV z)).mp (le_refl L)
  have hPSD := contactSpatialBlock_posSemidef ha' hv z had.2.1
  have ht : 0≤1+timeDerivative v z/L := by
    have h : (-1:ℝ)≤timeDerivative v z/L := (le_div_iff₀ ha').2 (by simpa using had.2.2.1)
    linarith
  have h := add_nonneg ht hPSD.trace_nonneg
  rw [contact_trace_heatDefect v ha'.ne' z,(contact_ordinary_jets hv z).1] at h
  have H : physDefect v z/L≤(n:ℝ)+1 := by linarith
  have H' := (div_le_iff₀ ha').mp H
  push_cast
  exact H'

/-- Genuine below/above loss bounds at a physical point. -/
theorem contactOpeningLoss_bounds {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hV : ∀ z,0<v z) {a0 a : ℝ} (ha0 : 1≤a0) (ha : a0≤a)
    (z : OrdinaryST n) (hf : 0≤physDefect v z) :
    (0≤contactOpeningLoss v a0 z a ∧ contactOpeningLoss v a0 z a≤1) ∧
    (a<contactOpening v a0 z→contactOpeningLoss v a0 z a=1) ∧
    (contactOpening v a0 z≤a→
      1-exp (-physDefect v z/a)≤contactOpeningLoss v a0 z a) := by
  rw [contactOpeningLoss_eq hv hV ha0 ha]
  have ha' : 0<a := zero_lt_one.trans_le (ha0.trans ha)
  have hf' : 0≤heatDefect v z := by rwa [(contact_ordinary_jets hv z).1]
  refine ⟨contactLoss_mem_Icc hv ha' z hf',?_,?_⟩
  · intro h
    have hc : ¬contactAdmissible v a0 a z :=
      fun hc=>h.not_ge ((contactOpening_le_iff ha0 (hV z)).mpr hc)
    unfold contactLoss
    rw [indicator_of_notMem hc,sub_zero]
  · intro h
    have hc := (contactOpening_le_iff ha0 (hV z)).mp h
    have hj := actual_contactJacobian_bounds hv ha' z hc.2.1 hc.2.2.1
    unfold contactLoss
    rw [indicator_of_mem hc,←(contact_ordinary_jets hv z).1]
    exact sub_le_sub_left (hj.2.1.trans hj.2.2) _

theorem contactOpeningLoss_interval_integrable {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hV : ∀ z,0<v z) {a0 b : ℝ} (ha0 : 1≤a0) (hb : a0≤b)
    (z : OrdinaryST n) (hf : 0≤physDefect v z) :
    IntervalIntegrable (fun a=>contactOpeningLoss v a0 z a-physDefect v z/a) volume a0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  let F : OrdinaryST n×ℝ→ℝ := Function.uncurry (contactOpeningLoss v a0)
  let e : ℝ→OrdinaryST n×ℝ := fun a=>(z,a)
  have hF : Measurable F := contactOpeningLoss_measurable hv hV a0
  have he : Measurable e := measurable_const.prodMk measurable_id
  have hEm0 : Measurable (F∘e) := hF.comp he
  have hfun : contactOpeningLoss v a0 z=F∘e := rfl
  have hEm : Measurable (contactOpeningLoss v a0 z) := by rw [hfun];exact hEm0
  have hInt : IntegrableOn (contactOpeningLoss v a0 z) (Ioc a0 b) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) hEm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have h := (contactOpeningLoss_bounds hv hV ha0 ha.1.le z hf).1
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hI' : IntegrableOn (fun a=>physDefect v z/a) (Ioc a0 b) := by
    have hc : ContinuousOn (fun a=>physDefect v z/a) (Icc a0 b) :=
      continuousOn_const.div continuousOn_id (fun a ha=>ne_of_gt
        (zero_lt_one.trans_le (ha0.trans ha.1)))
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact hInt.sub hI'

theorem actual_opening_pointwise_integral {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hV : ∀ z,0<v z) {a0 b : ℝ} (ha0 : 1≤a0)
    (z : OrdinaryST n) (hf : 0≤physDefect v z)
    (hb : contactOpening v a0 z≤b) :
    contactOpening v a0 z-physDefect v z*log (contactOpening v a0 z)-a0-
      (((n+1:ℕ):ℝ)*physDefect v z)/2≤
      ∫ a in a0..b,contactOpeningLoss v a0 z a-physDefect v z/a := by
  let L := contactOpening v a0 z
  have hL := contactOpening_ge v a0 z
  apply opening_pointwise_lower ha0 hL hb hf (by positivity)
    (contactOpening_defect_cap hv hV ha0 z)
  · intro a ha
    exact (contactOpeningLoss_bounds hv hV ha0 ha.1.le z hf).2.1 ha.2
  · intro a ha
    exact (contactOpeningLoss_bounds hv hV ha0 (hL.trans ha.1.le) z hf).2.2 ha.1.le
  · exact contactOpeningLoss_interval_integrable hv hV ha0 (hL.trans hb) z hf

theorem opening_integrable_error {a0 b C : ℝ} (ha0 : 1≤a0) (hb : a0≤b) (hC : 0≤C) :
    IntervalIntegrable (fun a=>C/(a*√a)) volume a0 b ∧
    (∫ a in a0..b,C/(a*√a))≤2*C := by
  have ha00 := zero_lt_one.trans_le ha0
  have hb0 := ha00.trans_le hb
  have hI : IntervalIntegrable (fun a=>C/(a*√a)) volume a0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact continuousOn_const.div (continuous_id.mul continuous_sqrt).continuousOn
      (fun a ha=>mul_ne_zero (ha00.trans_le ha.1).ne' (sqrt_pos.2 (ha00.trans_le ha.1)).ne')
  refine ⟨hI,?_⟩
  have hEq : (∫ a in a0..b,C/(a*√a))=(∫ a in a0..b,C*a^(-3/2:ℝ)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hb
    intro a ha
    have hp := ha00.trans ha.1
    change C/(a*√a)=C*a^(-3/2:ℝ)
    have hprod : a*√a=a^(3/2:ℝ) := by
      calc
        _=a^(1:ℝ)*a^(1/2:ℝ) := by rw [Real.rpow_one,←Real.sqrt_eq_rpow]
        _=_ := by rw [←Real.rpow_add hp];norm_num
    rw [hprod,div_eq_mul_inv,←Real.rpow_neg hp.le]
    congr 2 <;> ring
  rw [hEq,intervalIntegral.integral_const_mul,
    integral_rpow (r:=(-3/2:ℝ)) (Or.inr ⟨by norm_num,?_⟩)]
  · have h1 : a0^(-1/2:ℝ)≤1 := by
      exact Real.rpow_le_one_of_one_le_of_nonpos ha0 (by norm_num)
    have h2 : 0≤b^(-1/2:ℝ) := Real.rpow_nonneg hb0.le _
    have he : (-3/2:ℝ)+1 = -1/2 := by norm_num
    rw [he]
    nlinarith [mul_nonneg hC h2,mul_le_mul_of_nonneg_left h1 hC]
  · rw [uIcc_of_le hb]
    exact fun h=>ha00.not_ge h.1

end Caloric.Actual
