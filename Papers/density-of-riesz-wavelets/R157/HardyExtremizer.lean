import R157.HardyAnalyticCoefficients
namespace R157
open Real
open MeasureTheory
open Set Filter Metric Complex
open scoped Topology lp ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

def hardyExtremizer (z:ℂ):ℂ:=
  (1+z)/(Real.sqrt 2:ℂ)*Complex.exp (-(1-z)/(2*(1+z)))

lemma disk_one_add_ne_zero {z:ℂ}(hz:z∈ball (0:ℂ) 1):1+z ≠ 0:=by
  intro h
  have hZ:z= -1:=by linear_combination h
  subst z
  simpa [Metric.mem_ball,dist_zero_right] using hz

lemma hardyExtremizer_analytic:AnalyticOnNhd ℂ hardyExtremizer (ball 0 1):=by
  intro z hz
  have hDen:(2:ℂ)*(1+z) ≠ 0:=mul_ne_zero (by norm_num) (disk_one_add_ne_zero hz)
  have hS:(Real.sqrt 2:ℂ) ≠ 0:=by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num:0<(2:ℝ)))
  unfold hardyExtremizer
  fun_prop

lemma hardyExtremizer_zero_free {z:ℂ}(hz:z∈ball (0:ℂ) 1):hardyExtremizer z ≠ 0:=by
  exact mul_ne_zero (div_ne_zero (disk_one_add_ne_zero hz) (by exact_mod_cast
    (Real.sqrt_ne_zero'.mpr (by norm_num:0<(2:ℝ))))) (Complex.exp_ne_zero _)

lemma hardyExtremizer_exponent_re {z:ℂ}(hz:z∈ball (0:ℂ) 1):
    (-(1-z)/(2*(1+z))).re ≤ 0:=by
  have hZ:‖z‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hz
  rw [Complex.div_re]
  have hNum:(-(1-z)).re*(2*(1+z)).re+ (-(1-z)).im*(2*(1+z)).im=
      2*(‖z‖^2-1):=by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [←add_div,hNum]
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [norm_nonneg z]
  · exact Complex.normSq_nonneg _

lemma hardyExtremizer_pointwise {z:ℂ}(hz:z∈ball (0:ℂ) 1):
    ‖hardyExtremizer z‖^2 ≤ ‖1+z‖^2/2:=by
  unfold hardyExtremizer
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp]
  have hE:Real.exp ((-(1-z)/(2*(1+z))).re) ≤ 1:=by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (hardyExtremizer_exponent_re hz)
  have hS:0<Real.sqrt 2:=Real.sqrt_pos.2 (by norm_num)
  have hP:‖1+z‖/Real.sqrt 2*Real.exp ((-(1-z)/(2*(1+z))).re) ≤ ‖1+z‖/Real.sqrt 2:=
    mul_le_of_le_one_right (by positivity) hE
  refine (pow_le_pow_left₀ (by positivity) hP 2).trans_eq ?_
  rw [div_pow,Real.sq_sqrt (by norm_num:0 ≤ (2:ℝ))]

lemma hardyExtremizer_radial {r:ℝ}(hr:0<r)(hr1:r<1):
    circleAverage (fun z=>‖hardyExtremizer z‖^2) 0 r ≤ 1:=by
  have hC:sphere (0:ℂ) r⊆ball 0 1:=sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
  let f:=fun z:ℂ=>‖hardyExtremizer z‖^2
  let g:=fun z:ℂ=>‖1+z‖^2/2
  have hF:ContinuousOn f (sphere 0 r):=(hardyExtremizer_analytic.continuousOn.mono hC).norm.pow _
  have hG:Continuous g:=by unfold g;fun_prop
  have hMono:circleAverage f 0 r ≤ circleAverage g 0 r:=
    circleAverage_mono (hF.circleIntegrable hr.le)
      (hG.continuousOn.circleIntegrable hr.le) (fun z hz=>hardyExtremizer_pointwise (hC (by simpa [abs_of_pos hr] using hz)))
  let a:ℕ→ℂ:=fun n=>if n=0∨n=1 then 1 else 0
  have hPoly:hardyPolynomial a 2=(fun z=>1+z):=by funext z;norm_num [hardyPolynomial,Finset.sum_range_succ,a]
  have hI:circleAverage g 0 r=(1+r^2)/2:=by
    unfold g
    rw [show (fun z:ℂ=>‖1+z‖^2/2)=(fun z=>((1/2:ℝ)•‖hardyPolynomial a 2 z‖^2)) by rw [hPoly];funext z;simp;ring,
      circleAverage_fun_smul,hardyPolynomial_radial_parseval a 2 hr]
    norm_num [Finset.sum_range_succ,a]
    ring
  rw [hI] at hMono
  exact hMono.trans (by nlinarith [hr.le,hr1.le])

lemma hardyExtremizer_derivative:
    deriv hardyExtremizer 0=(2/(Real.sqrt 2:ℂ))*Complex.exp (-(1/2:ℂ)):=by
  have h1:HasDerivAt (fun z:ℂ=>1+z) 1 0:=by simpa using (hasDerivAt_id (0:ℂ)).const_add 1
  have h2:HasDerivAt (fun z:ℂ=>-(1-z)) 1 0:=by
    convert ((hasDerivAt_id (0:ℂ)).const_sub 1).neg using 1
    · funext z;rfl
    · norm_num
  have h3:HasDerivAt (fun z:ℂ=>2*(1+z)) 2 0:=by simpa using h1.const_mul 2
  have h4:HasDerivAt (fun z:ℂ=>-(1-z)/(2*(1+z))) 1 0:=by
    convert h2.div h3 (by norm_num: (2:ℂ)*(1+0) ≠ 0) using 1 <;> norm_num
  have h5:HasDerivAt (fun z:ℂ=>Complex.exp (-(1-z)/(2*(1+z))))
      (Complex.exp (-(1/2:ℂ))) 0:=by
    convert h4.cexp using 1 <;> norm_num
  have h6:HasDerivAt hardyExtremizer
      ((2/(Real.sqrt 2:ℂ))*Complex.exp (-(1/2:ℂ))) 0:=by
    convert (h1.div_const (Real.sqrt 2:ℂ)).mul h5 using 1
    · rfl
    · norm_num <;> ring
  exact h6.deriv

lemma hardyExtremizer_first_norm:
    ‖deriv hardyExtremizer 0‖=Real.sqrt (2/Real.exp 1):=by
  rw [hardyExtremizer_derivative,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp,show ‖(2:ℂ)‖=2 by norm_num,show (-(1/2:ℂ)).re= -(1/2:ℝ) by norm_num]
  have hS:0<Real.sqrt 2:=Real.sqrt_pos.2 (by norm_num)
  have h0:0 ≤ (2/Real.sqrt 2)*Real.exp (-(1/2)):=by positivity
  apply (sq_eq_sq₀ h0 (Real.sqrt_nonneg _)).mp
  rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num:0 ≤ (2:ℝ)),←Real.exp_nat_mul,
    Real.sq_sqrt (by positivity:0 ≤ 2/Real.exp 1),show ((2:ℕ):ℝ)*(-(1/2))=-1 by norm_num,Real.exp_neg]
  ring

/-- The exact first-coefficient supremum of all genuine nonvanishing
Hardy coefficient vectors, using the direct entropy method and explicit
source extremizer (without a factorization hypothesis). -/
theorem actual_zero_free_Hardy_first_coefficient:
    (∀a:ScalarHardy,‖a‖ ≤ 1→(∀z∈ball (0:ℂ) 1,hardyScalarFun a z ≠ 0)→
      ‖a 1‖ ≤ Real.sqrt (2/Real.exp 1))∧
    ∃a:ScalarHardy,‖a‖ ≤ 1 ∧ (∀z∈ball (0:ℂ) 1,hardyScalarFun a z ≠ 0)∧
      ‖a 1‖=Real.sqrt (2/Real.exp 1):=by
  constructor
  · intro a hNorm hZ
    rw [←hardyScalar_deriv_zero]
    apply zero_free_Hardy_first_coeff_entropy (hardyScalar_analytic _) hZ
    intro r hr hr1
    exact (hardyScalar_radial_energy a hr hr1).trans (by nlinarith [norm_nonneg a])
  · obtain ⟨a,ha,hEq,hCoeff⟩:=actual_analytic_Hardy_coefficients hardyExtremizer_analytic
      (fun r hr hr1=>hardyExtremizer_radial hr hr1)
    refine ⟨a,ha,fun z hz=>?_,?_⟩
    · rw [hEq hz]
      exact hardyExtremizer_zero_free hz
    · rw [hCoeff,hardyExtremizer_first_norm]
end
end R157
