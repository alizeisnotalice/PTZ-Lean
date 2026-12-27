import Caloric.ActualPointHitReflection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Draft exact density of the true first hitting time. The analytic
tail is obtained from the physical stopped law; its derivative is
proved through the ordinary Gaussian primitive. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Real Metric MeasureTheory ProbabilityTheory intervalIntegral

def rayScale (b t : ℝ) := b/√(2*t)

def rayCDFAnalytic (b t : ℝ) :=
  1-2*(∫ x in 0..rayScale b t,gaussianPDFReal 0 1 x)

def rayDensity (b t : ℝ) :=
  if 0<t then b/√(4*π*t^3)*exp (-b^2/(4*t)) else 0

theorem rayDensity_nonneg {b : ℝ} (hb : 0≤b) (t : ℝ) :
    0≤rayDensity b t := by
  unfold rayDensity
  split_ifs <;> positivity

theorem rayDensity_measurable (b : ℝ) :
    Measurable (rayDensity b) := by
  unfold rayDensity
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem rayDensity_continuousOn (b : ℝ) :
    ContinuousOn (rayDensity b) (Ioi 0) := by
  apply ContinuousOn.congr _ (fun t ht=>if_pos ht)
  have hD : Continuous (fun t : ℝ=>√(4*π*t^3)) := by fun_prop
  have hExp : ContinuousOn (fun t : ℝ=>exp (-b^2/(4*t))) (Ioi 0) := by
    apply Real.continuous_exp.comp_continuousOn
    exact continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
      (fun t ht=>mul_ne_zero (by norm_num : (4:ℝ)≠0) (ne_of_gt (show 0<t from ht)))
  exact (continuousOn_const.div hD.continuousOn (fun t ht=>by
    change 0<t at ht
    exact (sqrt_pos.2 (by positivity)).ne')).mul hExp

theorem centeredGaussian_scaled_tail {b : ℝ} {t : ℝ≥0} (ht : 0<t) :
    gaussianReal 0 (2*t) (Ioi b)=gaussianReal 0 1 (Ioi (rayScale b t)) := by
  let a := √(2*(t:ℝ))
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  have ha : 0<a := sqrt_pos.2 (by positivity)
  have ha2 : a^2=2*(t:ℝ) := sq_sqrt (by positivity)
  have hMap := gaussianReal_map_const_mul (μ:=0) (v:=1) a
  have hvar : (NNReal.mk (a^2) (sq_nonneg a))*1 = 2*t := by
    apply NNReal.eq
    simpa using ha2
  rw [mul_zero,hvar] at hMap
  have hset : (fun x : ℝ=>a*x) ⁻¹' Ioi b=Ioi (rayScale b t) := by
    ext x
    change b<a*x ↔ b/√(2*(t:ℝ))<x
    rw [div_lt_iff₀ ha,mul_comm]
  rw [←hMap,Measure.map_apply (by fun_prop) measurableSet_Ioi,hset]

theorem gaussian_unit_tail_real {x : ℝ} (hx:0≤x) :
    (gaussianReal 0 1 (Ioi x)).toReal=1/2-(∫ y in 0..x,gaussianPDFReal 0 1 y) := by
  let g := gaussianPDFReal 0 1
  have hg : Integrable g := integrable_gaussianPDFReal _ _
  have hTail (u : ℝ) : (gaussianReal 0 1 (Ioi u)).toReal=∫ y in Ioi u,g y := by
    rw [gaussianReal_apply_eq_integral _ (by norm_num),
      ENNReal.toReal_ofReal (integral_nonneg fun y=>gaussianPDFReal_nonneg _ _ _)]
  have hHalf := actual_centeredGaussian_positive_half (v:=1) one_ne_zero
  have hG0 := hTail 0
  rw [hHalf] at hG0
  norm_num at hG0
  have hi := integral_Ioi_sub_Ioi (a:=0) (b:=x) hg.integrableOn hx
  rw [hTail]
  linarith

theorem actual_ray_CDF_analytic {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) (i : Fin n) {b : ℝ} (hb : 0<b) {t : ℝ≥0} (ht : 0<t) :
    (P (exitBefore .forward (rayDomain i b) (rayPole n) t)).toReal=
      rayCDFAnalytic b t := by
  rw [actual_ray_CDF hP i hb ht,centeredGaussian_scaled_tail ht,ENNReal.toReal_mul]
  have hScale : 0≤rayScale b t := by unfold rayScale;positivity
  rw [gaussian_unit_tail_real hScale]
  unfold rayCDFAnalytic
  norm_num
  ring

theorem rayScale_hasDerivAt (b : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (rayScale b) (-b/(√(2*t))^3) t := by
  have hq : 0<√(2*t) := sqrt_pos.2 (by positivity)
  have hbase : HasDerivAt (fun t : ℝ=>2*t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hS := (Real.hasDerivAt_sqrt (by positivity : (2*t:ℝ)≠0)).comp t hbase
  have hQ := (hasDerivAt_const t b).div hS hq.ne'
  convert hQ using 1
  · rfl
  · simp only [Function.comp_apply]
    field_simp [hq.ne'] <;> ring

theorem gaussian_unit_pdf_continuous : Continuous (gaussianPDFReal 0 1) := by
  simp only [gaussianPDFReal_def]
  fun_prop

/-- The CDF derivative equals the literal ray density p_b(t) in the
paper, with the generator-Delta (variance 2t) normalization. -/
theorem rayCDFAnalytic_hasDerivAt (b : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (rayCDFAnalytic b) (rayDensity b t) t := by
  let x := rayScale b t
  let r := √(2*t)
  let s := √(2*π)
  have hr : 0<r := sqrt_pos.2 (by positivity)
  have hs : 0<s := sqrt_pos.2 (by positivity)
  have hr2 : r^2=2*t := sq_sqrt (by positivity)
  have hs2 : s^2=2*π := sq_sqrt (by positivity)
  have hG := intervalIntegral.integral_hasDerivAt_right
    (gaussian_unit_pdf_continuous.intervalIntegrable 0 x)
    gaussian_unit_pdf_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    gaussian_unit_pdf_continuous.continuousAt
  have hF := ((hG.comp t (rayScale_hasDerivAt b ht)).const_mul 2).const_sub 1
  convert hF using 1
  · rfl
  · change rayDensity b t = -(2*(gaussianPDFReal 0 1 x*(-b/r^3)))
    unfold rayDensity
    rw [if_pos ht,gaussianPDFReal_def]
    simp only [NNReal.coe_one,sub_zero,mul_one]
    have hExp : -x^2/2= -b^2/(4*t) := by
      unfold x rayScale
      change -(b/r)^2/2=_
      rw [div_pow,hr2]
      ring
    have hDen : √(4*π*t^3)=s*r^3/2 := by
      have hEq : (s*r^3/2)^2=4*π*t^3 := by
        calc
          _=s^2*(r^2)^3/4 := by ring
          _=_ := by rw [hs2,hr2];ring
      rw [←hEq,Real.sqrt_sq (by positivity)]
    rw [hExp,hDen]
    change b/(s*r^3/2)*_ = -(2*(s⁻¹*_*(-b/r^3)))
    field_simp [hr.ne',hs.ne'] <;> ring

theorem rayDensity_integral_positive_interval (b : ℝ) {a t : ℝ}
    (ha : 0<a) (hat : a≤t) :
    (∫ s in a..t,rayDensity b s)=rayCDFAnalytic b t-rayCDFAnalytic b a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs
    rw [uIcc_of_le hat] at hs
    exact rayCDFAnalytic_hasDerivAt b (ha.trans_le hs.1)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hat]
    exact (rayDensity_continuousOn b).mono fun x hx=>ha.trans_le hx.1

end Caloric.Actual
