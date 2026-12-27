import Caloric.ActualRayReturn
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Draft exact real Laplace transform of the point-hitting density.
A differentiable bijection of the positive half-line onto all R,
u-c/u, together with u↦c/u symmetry proves the singular Gaussian
integral directly; no special-function transform is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Real Metric MeasureTheory ProbabilityTheory

def rayGaussianShift (c u : ℝ) := exp (-(u-c/u)^2)

theorem rayShift_inv_image {c : ℝ} (hc : 0<c) :
    (fun u : ℝ=>c/u) '' Ioi 0=Ioi 0 := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩;exact div_pos hc hu
  · intro hx
    refine ⟨c/x,div_pos hc hx,?_⟩
    field_simp [hc.ne',(show 0<x from hx).ne']

theorem rayShift_inv_inj {c : ℝ} (hc : 0<c) :
    InjOn (fun u : ℝ=>c/u) (Ioi 0) := by
  intro u hu v hv he
  have hu0 : u≠0 := ne_of_gt hu
  have hv0 : v≠0 := ne_of_gt hv
  field_simp [hu0,hv0] at he
  exact he.symm

theorem rayShift_image {c : ℝ} (hc : 0<c) :
    (fun u : ℝ=>u-c/u) '' Ioi 0=univ := by
  ext x
  constructor
  · intro;trivial
  · intro
    let D := √(x^2+4*c)
    have hD : 0<D := sqrt_pos.2 (by positivity)
    have hDsq : D^2=x^2+4*c := sq_sqrt (by positivity)
    have hD' : |x|<D := by nlinarith [sq_abs x,abs_nonneg x]
    let u := (x+D)/2
    have hu : 0<u := by unfold u; linarith [neg_abs_le x]
    refine ⟨u,hu,?_⟩
    have hU : u^2-x*u-c=0 := by unfold u; nlinarith only [hDsq]
    field_simp [hu.ne']
    nlinarith only [hU]

theorem rayShift_inj {c : ℝ} (hc : 0<c) :
    InjOn (fun u : ℝ=>u-c/u) (Ioi 0) := by
  intro u hu v hv he
  change 0<u at hu
  change 0<v at hv
  rcases lt_trichotomy u v with hlt|heq|hgt
  · have hh := div_le_div_of_nonneg_left hc.le hu hlt.le
    exfalso;linarith
  · exact heq
  · have hh := div_le_div_of_nonneg_left hc.le hv hgt.le
    exfalso;linarith

theorem rayShift_deriv {c : ℝ} {u : ℝ} (hu : 0<u) :
    HasDerivAt (fun x : ℝ=>x-c/x) (1+c/u^2) u := by
  have h := (hasDerivAt_id u).sub ((hasDerivAt_const u c).div
    (hasDerivAt_id u) hu.ne')
  convert h using 1
  · rfl
  · simp [sub_neg_eq_add,neg_div]

theorem rayGaussianShift_integral {c : ℝ} (hc : 0<c) :
    (∫ u in Ioi 0,rayGaussianShift c u)=√π/2 := by
  let g (x : ℝ) := exp (-x^2)
  let F (u : ℝ) := u-c/u
  let H (u : ℝ) := rayGaussianShift c u
  have hDeriv (u : ℝ) (hu:u∈Ioi (0:ℝ)) :
      HasDerivWithinAt F (1+c/u^2) (Ioi 0) u :=
    (rayShift_deriv hu).hasDerivWithinAt
  have hI : Integrable g := by
    simpa [g] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have hI' := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hDeriv (rayShift_inj hc) g).mp (by rw [rayShift_image hc];exact hI.integrableOn)
  have hEq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hDeriv (rayShift_inj hc) g
  rw [rayShift_image hc,setIntegral_univ] at hEq
  have hI'' : IntegrableOn (fun u=>(1+c/u^2)*H u) (Ioi 0) := by
    apply hI'.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change |1+c/u^2| * g (F u)=(1+c/u^2)*H u
    rw [abs_of_nonneg (by positivity : 0≤1+c/u^2)]
    rfl
  have hEq' : (∫ u in Ioi 0,(1+c/u^2)*H u)=√π := by
    rw [←show (∫ x,g x)=√π by simpa [g] using integral_gaussian 1]
    rw [hEq]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change (1+c/u^2)*H u=|1+c/u^2| * g (F u)
    rw [abs_of_nonneg (by positivity : 0≤1+c/u^2)]
    rfl
  have hHT : Measurable H := by unfold H rayGaussianShift;fun_prop
  have hIH : IntegrableOn H (Ioi 0) := by
    apply Integrable.mono' hI'' hHT.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hN : 0≤H u := exp_nonneg _
    rw [Real.norm_of_nonneg hN]
    nlinarith [mul_nonneg (by positivity : 0≤c/u^2) hN]
  have hIJ : IntegrableOn (fun u=>c/u^2*H u) (Ioi 0) := by
    apply Integrable.mono' hI'' ((measurable_const.div (measurable_id.pow_const 2)).mul hHT).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hN : 0≤H u := exp_nonneg _
    change ‖c/u^2*H u‖≤(1+c/u^2)*H u
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hN)]
    nlinarith
  have hD (u : ℝ) (hu:u∈Ioi (0:ℝ)) :
      HasDerivWithinAt (fun x : ℝ=>c/x) (-c/u^2) (Ioi 0) u := by
    have h := (hasDerivAt_const u c).div (hasDerivAt_id u) (ne_of_gt (show 0<u from hu))
    apply HasDerivAt.hasDerivWithinAt
    convert h using 1 <;> first | rfl | simp
  have hInv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hD (rayShift_inv_inj hc) H
  rw [rayShift_inv_image hc] at hInv
  have hInv' : (∫ u in Ioi 0,H u)=(∫ u in Ioi 0,c/u^2*H u) := by
    rw [hInv]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change |-c/u^2| * H (c/u)=c/u^2*H u
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg u))]
    have hH : H (c/u)=H u := by
      unfold H rayGaussianShift
      congr 1
      field_simp [hc.ne',ne_of_gt (show 0<u from hu)] <;> ring
    rw [hH]
    ring
  have hSum : (∫ u in Ioi 0,(1+c/u^2)*H u)=
      (∫ u in Ioi 0,H u)+(∫ u in Ioi 0,c/u^2*H u) := by
    simp_rw [add_mul,one_mul]
    exact integral_add hIH hIJ
  rw [hSum,←hInv'] at hEq'
  linarith

theorem rayDensityLaplace_integral {b H : ℝ} (hb : 0<b) (hH : 0<H) :
    (∫ t in Ioi 0,rayDensity b t*exp (-t/H^2))=exp (-b/H) := by
  let c := b/(2*H)
  have hc : 0<c := by positivity
  let T (u : ℝ) := (b/(2*u))^2
  let g (t : ℝ) := rayDensity b t*exp (-t/H^2)
  have hTimg : T '' Ioi 0=Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      change 0<u at hu
      change 0<T u
      unfold T;positivity
    · intro hx
      change 0<x at hx
      refine ⟨b/(2*√x),show 0<b/(2*√x) by positivity,?_⟩
      unfold T
      field_simp [hb.ne',sqrt_pos.2 hx |>.ne']
      rw [sq_sqrt hx.le]
  have hTinj : InjOn T (Ioi 0) := by
    intro u hu v hv he
    change 0<u at hu
    change 0<v at hv
    unfold T at he
    have hp : 0<b/(2*u)+b/(2*v) := by positivity
    have hh : (b/(2*u)-b/(2*v))*(b/(2*u)+b/(2*v))=0 := by nlinarith only [he]
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hp.ne')
    field_simp [hu.ne',hv.ne',hb.ne'] at hx
    linarith
  have hd (u : ℝ) (hu:u∈Ioi (0:ℝ)) :
      HasDerivWithinAt T (-b^2/(2*u^3)) (Ioi 0) u := by
    change 0<u at hu
    have hh := ((hasDerivAt_const u b).div ((hasDerivAt_id u).const_mul 2)
      (show 2*u≠0 by positivity)).pow 2
    apply HasDerivAt.hasDerivWithinAt
    convert hh using 1
    · rfl
    · change -b^2/(2*u^3)=2*(b/(2*u))^1*((0*(2*u)-b*(2*1))/(2*u)^2)
      field_simp [hu.ne'] <;> ring
  have hCv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hTinj g
  rw [hTimg] at hCv
  change (∫ t in Ioi 0,g t)=_
  rw [hCv]
  have hPoint (u : ℝ) (hu:0<u) :
      |-b^2/(2*u^3)| * g (T u)=(2/√π)*exp (-2*c)*rayGaussianShift c u := by
    have hTu : 0<T u := by unfold T;positivity
    unfold g rayDensity
    rw [if_pos hTu,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg b)) (by positivity))]
    have hS : √(4*π*(T u)^3)=2*√π*(b/(2*u))^3 := by
      have he : (2*√π*(b/(2*u))^3)^2=4*π*(T u)^3 := by
        unfold T
        rw [mul_pow,mul_pow,sq_sqrt pi_pos.le]
        ring
      rw [←he,Real.sqrt_sq (by positivity)]
    rw [hS]
    have heA : -(-b^2/(2*u^3))*(b/(2*√π*(b/(2*u))^3)*exp (-b^2/(4*T u))*exp (-T u/H^2))=
        (-(-b^2/(2*u^3))*(b/(2*√π*(b/(2*u))^3)))*(exp (-b^2/(4*T u))*exp (-T u/H^2)) := by ring
    rw [heA,←Real.exp_add]
    have hExp : -b^2/(4*T u)+ -T u/H^2= -2*c-(u-c/u)^2 := by
      unfold T c
      field_simp [hb.ne',hH.ne',hu.ne'] <;> ring
    rw [hExp,sub_eq_add_neg,Real.exp_add]
    unfold rayGaussianShift
    field_simp [hb.ne',hu.ne',sqrt_pos.2 pi_pos |>.ne'] <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu=>by rw [smul_eq_mul,hPoint u hu])]
  rw [integral_const_mul,rayGaussianShift_integral hc]
  have he : -2*c= -b/H := by unfold c;ring
  rw [he]
  field_simp [sqrt_pos.2 pi_pos |>.ne']

end Caloric.Actual
