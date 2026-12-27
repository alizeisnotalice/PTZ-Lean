import Caloric.ActualRayLaplaceLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Draft literal exterior static-attempt kernel and its integrated
release response. Uses the exact ray density from actual hitting law.
The bounded-interval killed kernel and full renewal contraction
remain distinct analytic tasks. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory intervalIntegral

def releaseGaussian (h x : ℝ) := (√(4*π*h))⁻¹*exp (-x^2/(4*h))

def exteriorAttemptDensity (h r : ℝ) :=
  ∫ x in Ioi 0,releaseGaussian h x*rayDensity x r

def exteriorB (h r : ℝ) := √h/(2*π*√r*(h+r))

theorem releaseGaussian_actual_pdf {h : ℝ≥0} (hh : 0<h) (x : ℝ) :
    releaseGaussian h x=gaussianPDFReal 0 (2*h) x := by
  unfold releaseGaussian
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_mul,NNReal.coe_ofNat,sub_zero]
  have he : 2*π*(2*(h:ℝ))=4*π*(h:ℝ) := by ring
  have hD : 2*(2*(h:ℝ))=4*(h:ℝ) := by ring
  rw [he,hD]

theorem positive_gaussian_first_moment {a : ℝ} (ha : 0<a) :
    (∫ x in Ioi 0,x*exp (-a*x^2))=1/(2*a) := by
  let g (x : ℝ) := exp (-a*x)
  have h := integral_comp_rpow_Ioi g (p:=2) (by norm_num)
  have he : (fun x : ℝ=>(abs (2:ℝ) * x^(2-1:ℝ)) • g (x^(2:ℝ)))=
      (fun x=>2*(x*exp (-a*x^2))) := by
    funext x
    norm_num [g,Real.rpow_natCast]
    ring
  rw [he,MeasureTheory.integral_const_mul] at h
  have hh : (∫ x in Ioi 0,g x)=1/a := by
    unfold g
    rw [integral_exp_mul_Ioi (neg_neg_of_pos ha)]
    simp
  rw [hh] at h
  have hA : 1/(2*a)=(1/a)/2 := by ring
  rw [hA]
  linarith

/-- Actual adjacent exterior attempt density by integration of the
free coordinate Gaussian against the true return-time p_x. -/
theorem exteriorAttemptDensity_eq {h r : ℝ} (hh : 0<h) (hr : 0<r) :
    exteriorAttemptDensity h r=exteriorB h r := by
  let a := (h+r)/(4*h*r)
  have ha : 0<a := by unfold a;positivity
  have hp : 0<√π := sqrt_pos.2 pi_pos
  have hhS : 0<√h := sqrt_pos.2 hh
  have hrS : 0<√r := sqrt_pos.2 hr
  let C := ((√(4*π*h))*(√(4*π*r^3)))⁻¹
  have he (x : ℝ) (hx:0<x) :
      releaseGaussian h x*rayDensity x r=C*(x*exp (-a*x^2)) := by
    unfold releaseGaussian rayDensity C a
    rw [if_pos hr]
    have heq : -x^2/(4*h)+ -x^2/(4*r)=-((h+r)/(4*h*r))*x^2 := by
      field_simp [hh.ne',hr.ne'] <;> ring
    rw [show (√(4 * π * h))⁻¹ * exp (-x^2/(4*h)) *
        (x / √(4*π*r^3) * exp (-x^2/(4*r)))=
      ((√(4*π*h)*√(4*π*r^3))⁻¹*x)*
        (exp (-x^2/(4*h))*exp (-x^2/(4*r))) by ring,
      ←Real.exp_add,heq]
    ring
  unfold exteriorAttemptDensity
  have heq : EqOn (fun x=>releaseGaussian h x*rayDensity x r)
      (fun x=>C*(x*exp (-a*x^2))) (Ioi (0:ℝ)) := fun x hx=>he x hx
  rw [setIntegral_congr_fun measurableSet_Ioi heq,MeasureTheory.integral_const_mul,
    positive_gaussian_first_moment ha]
  have hD1 : √(4*π*h)=2*√π*√h := by
    have h : (2*√π*√h)^2=4*π*h := by
      rw [mul_pow,mul_pow,sq_sqrt pi_pos.le,sq_sqrt hh.le];ring
    rw [←h,sqrt_sq (by positivity)]
  have hD2 : √(4*π*r^3)=2*√π*(√r)^3 := by
    have h : (2*√π*(√r)^3)^2=4*π*r^3 := by
      calc
        _=4*(√π)^2*((√r)^2)^3 := by ring
        _=_ := by rw [sq_sqrt pi_pos.le,sq_sqrt hr.le]
    rw [←h,sqrt_sq (by positivity)]
  unfold C exteriorB a
  rw [hD1,hD2]
  field_simp [hp.ne',hhS.ne',hrS.ne',hh.ne',hr.ne',ne_of_gt (add_pos hh hr),
    pi_pos.ne'] <;> rw [sq_sqrt pi_pos.le,sq_sqrt hh.le,sq_sqrt hr.le] <;> ring

def exteriorJ (r : ℝ) := (r^(-1/2:ℝ)-Real.arctan (r^(-1/2:ℝ)))/π

theorem exteriorB_upper {h r : ℝ} (hh : 0≤h) (hr : 0<r) :
    exteriorB h r≤√h/(2*π*r^(3/2:ℝ)) := by
  unfold exteriorB
  apply div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity)
  have he : r^(3/2:ℝ)=√r*r := by
    rw [sqrt_eq_rpow]
    calc
      _=r^(1/2:ℝ)*r^(1:ℝ) := by rw [←rpow_add hr];norm_num
      _=_ := by rw [rpow_one]
  rw [he]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hh) (by positivity)

theorem exteriorB_integral_eq_J {r : ℝ} (hr : 0<r) :
    (∫ h in 0..1,exteriorB h r)=exteriorJ r := by
  let u (h : ℝ) := √(h/r)
  let F (h : ℝ) := (u h-Real.arctan (u h))/π
  have hU : Continuous u := continuous_sqrt.comp (continuous_id.div_const r)
  have hF : Continuous F := (hU.sub (Real.continuous_arctan.comp hU)).div_const π
  have hB : ContinuousOn (fun h=>exteriorB h r) (Icc 0 1) := by
    unfold exteriorB
    apply continuous_sqrt.continuousOn.div
      ((continuous_const.mul (continuous_id.add_const r)).continuousOn)
    intro h hh
    have h0 : 0≤h := hh.1
    exact ne_of_gt (by positivity : 0<2*π*√r*(h+r))
  have hd (h : ℝ) (hh : 0<h) : HasDerivAt F (exteriorB h r) h := by
    have hu0 : 0<u h := sqrt_pos.2 (div_pos hh hr)
    have hu2 : (u h)^2=h/r := sq_sqrt (div_nonneg hh.le hr.le)
    have hdU := (Real.hasDerivAt_sqrt (div_pos hh hr).ne').comp h ((hasDerivAt_id h).div_const r)
    have hdU' : HasDerivAt u ((1/(2*u h))*(1/r)) h := by
      convert hdU using 1 <;> rfl
    have hA := (Real.hasDerivAt_arctan (u h)).comp h hdU'
    have hF' := (hdU'.sub hA).div_const π
    convert hF' using 1
    · rfl
    · have he : u h=√h/√r := Real.sqrt_div hh.le r
      have hh0 : 0<√h := sqrt_pos.2 hh
      have hr0 : 0<√r := sqrt_pos.2 hr
      have hprod : (1+(u h)^2)=(h+r)/r := by rw [hu2];field_simp [hr.ne'] <;> ring
      rw [hprod,he]
      unfold exteriorB
      have hUrel : u h*√r=√h := by rw [he];field_simp [hr0.ne']
      have hp : 0<π := pi_pos
      field_simp [hh0.ne',hr.ne',hr0.ne',hp.ne',ne_of_gt (add_pos hh hr)] <;>
        nlinarith [hUrel,hu2,sq_sqrt hh.le,sq_sqrt hr.le]
  have hi : IntervalIntegrable (fun h=>exteriorB h r) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact hB
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hF.continuousOn
    (fun h hh=>hd h hh.1) hi]
  have he : u 1=r^(-1/2:ℝ) := by
    unfold u
    rw [one_div,Real.sqrt_eq_rpow,Real.inv_rpow hr.le,←Real.rpow_neg hr.le]
    ring
  simp [F,u,exteriorJ,←he]

theorem exteriorJ_hasDerivAt {r : ℝ} (hr : 0<r) :
    HasDerivAt exteriorJ (-1/(2*π*r^(3/2:ℝ)*(1+r))) r := by
  let u (s : ℝ) := s^(-1/2:ℝ)
  have hu : HasDerivAt u ((-1/2:ℝ)*r^((-1/2:ℝ)-1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have ha := (Real.hasDerivAt_arctan (u r)).comp r hu
  have h := (hu.sub ha).div_const π
  convert h using 1
  · rfl
  · have he : (1+(u r)^2)=1+r⁻¹ := by
      unfold u
      rw [←rpow_natCast,←rpow_mul hr.le]
      norm_num only [Nat.cast_ofNat]
      rw [rpow_neg hr.le,rpow_one]
    have hp : r^(3/2:ℝ)≠0 := (rpow_pos_of_pos hr _).ne'
    rw [he,show (-1/2:ℝ)-1=-(3/2:ℝ) by norm_num,Real.rpow_neg hr.le]
    field_simp [hp,hr.ne',pi_pos.ne'] <;> ring

end Caloric.Actual
