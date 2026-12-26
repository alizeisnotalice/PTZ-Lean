import R157.HardyScalarSeries
import R157.HardyCircleMeanBasic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
namespace R157
open Real
open MeasureTheory
open Set Filter Metric Complex Finset
open scoped Topology ComplexConjugate lp ENNReal
noncomputable section
set_option maxHeartbeats 1300000

lemma circle_monomial_mean {r:ℝ}(hr:0<r)(n:ℕ):
    circleAverage (fun z:ℂ=>z^n) 0 r=(0:ℂ)^n:=by
  exact analytic_closedBall_circleMean hr (by fun_prop)
lemma circle_conj_monomial_mean {r:ℝ}(hr:0<r)(n:ℕ):
    circleAverage (fun z:ℂ=>conj (z^n)) 0 r=conj ((0:ℂ)^n):=by
  have H:=Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm
    (((by fun_prop:Continuous (fun z:ℂ=>z^n)).continuousOn :
      ContinuousOn (fun z:ℂ=>z^n) (sphere 0 r)).circleIntegrable hr.le)
  change circleAverage (Complex.conjCLE.toContinuousLinearMap ∘ (fun z:ℂ=>z^n)) 0 r=Complex.conjCLE ((0:ℂ)^n)
  rw [circle_monomial_mean hr] at H
  exact H

/-- Exact radial monomial orthogonality on the actual geometric circle. -/
theorem circle_mixed_monomial_mean {r:ℝ}(hr:0<r)(j k:ℕ):
    circleAverage (fun z:ℂ=>z^j*conj (z^k)) 0 r=
      if j=k then ((r:ℂ)^(2*j)) else 0:=by
  classical
  rcases le_total j k with hjk|hkj
  · obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le hjk
    subst k
    have hEq:EqOn (fun z:ℂ=>z^j*conj (z^(j+n)))
        (fun z=>(r:ℂ)^(2*j)•conj (z^n)) (sphere 0 |r|):=by
      intro z hz
      have hZ:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right,abs_of_pos hr] using hz
      change z^j*conj (z^(j+n))=(r:ℂ)^(2*j)*conj (z^n)
      have hPair:(z*conj z)^j=(r:ℂ)^(2*j):=by
        rw [Complex.mul_conj',hZ,pow_mul]
      rw [←hPair,pow_add,map_mul,map_pow,mul_pow]
      ring
    rw [circleAverage_congr_sphere hEq,circleAverage_fun_smul,circle_conj_monomial_mean hr]
    by_cases h:n=0
    · subst n;simp
    · simp [h,show j≠j+n by omega]
  · obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le hkj
    subst j
    have hEq:EqOn (fun z:ℂ=>z^(k+n)*conj (z^k))
        (fun z=>(r:ℂ)^(2*k)•z^n) (sphere 0 |r|):=by
      intro z hz
      have hZ:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right,abs_of_pos hr] using hz
      change z^(k+n)*conj (z^k)=(r:ℂ)^(2*k)*z^n
      have hPair:(z*conj z)^k=(r:ℂ)^(2*k):=by
        rw [Complex.mul_conj',hZ,pow_mul]
      rw [←hPair,pow_add,map_pow,mul_pow]
      ring
    rw [circleAverage_congr_sphere hEq,circleAverage_fun_smul,circle_monomial_mean hr]
    by_cases h:n=0
    · subst n;simp
    · simp [h,show k+n≠k by omega]

def hardyPolynomial (a:ℕ→ℂ)(N:ℕ)(z:ℂ):ℂ:=∑j∈Finset.range N,a j*z^j
lemma hardyPolynomial_continuous (a:ℕ→ℂ)(N:ℕ):Continuous (hardyPolynomial a N):=by
  unfold hardyPolynomial;fun_prop

/-- The full actual finite radial Parseval formula; no Hardy-space
Fourier identity is postulated. -/
theorem hardyPolynomial_radial_parseval (a:ℕ→ℂ)(N:ℕ){r:ℝ}(hr:0<r):
    circleAverage (fun z=>‖hardyPolynomial a N z‖^2) 0 r=
      ∑j∈Finset.range N,‖a j‖^2*r^(2*j):=by
  let q:=fun z:ℂ=>hardyPolynomial a N z*conj (hardyPolynomial a N z)
  let F:=fun j k:ℕ=>fun z:ℂ=>(a j*conj (a k))*(z^j*conj (z^k))
  have hFc:∀j k,Continuous (F j k):=by intro j k;unfold F;fun_prop
  have hEq:q=(fun z=>∑j∈Finset.range N,∑k∈Finset.range N,F j k z):=by
    funext z
    unfold q hardyPolynomial F
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_mul]
    ring
  have hOuter:∀j∈Finset.range N,CircleIntegrable (fun z=>∑k∈Finset.range N,F j k z) 0 r:=by
    intro j hj
    apply ContinuousOn.circleIntegrable hr.le
    exact continuousOn_finsetSum _ (fun k _=>(hFc j k).continuousOn)
  have hInner:∀j,circleAverage (fun z=>∑k∈Finset.range N,F j k z) 0 r=
      ∑k∈Finset.range N,circleAverage (F j k) 0 r:=by
    intro j
    exact circleAverage_fun_sum (fun k _=>(hFc j k).continuousOn.circleIntegrable hr.le)
  have hTerm:∀j k,circleAverage (F j k) 0 r=
      (a j*conj (a k))*(if j=k then ((r:ℂ)^(2*j)) else 0):=by
    intro j k
    change circleAverage (fun z:ℂ=>(a j*conj (a k))•(z^j*conj (z^k))) 0 r=_
    rw [circleAverage_fun_smul,circle_mixed_monomial_mean hr]
    rfl
  have hAvg:circleAverage q 0 r=((∑j∈Finset.range N,‖a j‖^2*r^(2*j):ℝ):ℂ):=by
    rw [hEq,circleAverage_fun_sum hOuter]
    simp only [hInner,hTerm]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl,Complex.mul_conj']
    · intro k hk hne
      rw [if_neg (Ne.symm hne),mul_zero]
    · exact fun h=>False.elim (h hj)
  have hC:Continuous q:=(hardyPolynomial_continuous a N).mul
    (Complex.continuous_conj.comp (hardyPolynomial_continuous a N))
  have hRe:=Complex.reCLM.circleAverage_comp_comm (hC.continuousOn.circleIntegrable hr.le (c:=0))
  have he:(fun z=>‖hardyPolynomial a N z‖^2)=Complex.reCLM ∘ q:=by
    funext z
    change ‖hardyPolynomial a N z‖^2=(q z).re
    unfold q
    rw [Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_re]
  rw [he,hRe,hAvg]
  rfl

/-- Circle means depend continuously on actual uniform convergence
on that circle. -/
theorem circleAverage_uniform_limit {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
    {r:ℝ}(hr:0<r){F:ℕ→ℂ→E}{f:ℂ→E}
    (hU:TendstoUniformlyOn F f atTop (sphere 0 r))
    (hF:∀n,ContinuousOn (F n) (sphere 0 r))(hf:ContinuousOn f (sphere 0 r)):
    Tendsto (fun n=>circleAverage (F n) 0 r) atTop (𝓝 (circleAverage f 0 r)):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hU) (ε/2) (half_pos hε)] with n hn
  rw [dist_eq_norm,←circleAverage_sub ((hF n).circleIntegrable hr.le) (hf.circleIntegrable hr.le)]
  refine norm_circleAverage_le_circleAverage_norm.trans_lt ?_
  have HB:circleAverage (fun z=>‖(F n-f) z‖) 0 r≤ε/2:=by
    apply circleAverage_mono_on_of_le_circle ((hF n).sub hf |>.norm |>.circleIntegrable hr.le)
    intro z hz
    rw [abs_of_pos hr] at hz
    change ‖F n z-f z‖≤ε/2
    rw [←dist_eq_norm,dist_comm]
    exact (hn z hz).le
  exact HB.trans_lt (by linarith)

/-- A generic exact radial Parseval identity for any coefficient
function with absolutely summable geometric-bound sequence on this
radius. It also applies to Taylor coefficients of the explicit
extremizer before establishing ℓ² membership. -/
theorem hardy_radial_parseval_of_summable (a:ℕ→ℂ){r:ℝ}(hr:0<r)
    (hS:Summable (fun n:ℕ=>‖a n‖*r^n)):
    circleAverage (fun z=>‖∑'n:ℕ,a n*z^n‖^2) 0 r=∑'n:ℕ,‖a n‖^2*r^(2*n):=by
  let p:=fun N=>hardyPolynomial a N
  let f:=fun z:ℂ=>∑'n:ℕ,a n*z^n
  have hU:TendstoUniformlyOn p f atTop (sphere 0 r):=
    tendstoUniformlyOn_tsum_nat hS (fun n z hz=>by
      have hZ:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
      rw [norm_mul,norm_pow,hZ])
  have hP:∀N,ContinuousOn (p N) (sphere (0:ℂ) r):=
    fun N=>(hardyPolynomial_continuous a N).continuousOn
  have hF:ContinuousOn f (sphere (0:ℂ) r):=hU.continuousOn (Frequently.of_forall hP)
  let B:=∑' n:ℕ,‖a n‖*r^n
  have hBn:0≤B:=tsum_nonneg (fun _=>by positivity)
  have hPB:∀N z,z∈sphere (0:ℂ) r→‖p N z‖≤B:=by
    intro N z hz
    have hZ:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,norm_pow,hZ]
    exact hS.sum_le_tsum _ (fun _ _=>by positivity)
  have hFB:∀z∈sphere (0:ℂ) r,‖f z‖≤B:=by
    intro z hz
    have hZ:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
    have hS':Summable (fun n:ℕ=>‖a n*z^n‖):=by simpa [norm_mul,norm_pow,hZ] using hS
    simpa only [f,B,norm_mul,norm_pow,hZ] using norm_tsum_le_tsum_norm hS'
  have hU2:TendstoUniformlyOn (fun N z=>‖p N z‖^2) (fun z=>‖f z‖^2) atTop (sphere 0 r):=by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hD:0<2*B+1:=by linarith
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hU) (ε/(2*B+1)) (div_pos hε hD)] with N hN z hz
    have hD1:|‖p N z‖-‖f z‖|≤‖p N z-f z‖:=abs_norm_sub_norm_le _ _
    have hD2:‖p N z-f z‖<ε/(2*B+1):=by rw [←dist_eq_norm,dist_comm];exact hN z hz
    have hB2:‖p N z‖+‖f z‖≤2*B:=by linarith [hPB N z hz,hFB z hz]
    rw [dist_comm,Real.dist_eq,show ‖p N z‖^2-‖f z‖^2=(‖p N z‖-‖f z‖)*(‖p N z‖+‖f z‖) by ring,
      abs_mul,abs_of_nonneg (show 0 ≤ ‖p N z‖+‖f z‖ by positivity)]
    refine (mul_le_mul_of_nonneg_right hD1 (by positivity)).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hB2 (norm_nonneg _)).trans_lt ?_
    calc
      ‖p N z-f z‖*(2*B)≤‖p N z-f z‖*(2*B+1):=mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _<ε:=by rw [←lt_div_iff₀ hD];exact hD2
  have hMean:=circleAverage_uniform_limit hr hU2 (fun N=>(hP N).norm.pow _) (hF.norm.pow _)
  have hSeq:Summable (fun n:ℕ=>‖a n‖^2*r^(2*n)):=by
    have hDom:Summable (fun n:ℕ=>B*(‖a n‖*r^n)):=Summable.mul_left B hS
    apply Summable.of_nonneg_of_le (fun _=>by positivity) (fun n=>?_) hDom
    have hTerm:‖a n‖*r^n≤B:=by
      have HH:=hS.sum_le_tsum ({n}:Finset ℕ) (fun i _=>show 0≤‖a i‖*r^i by positivity)
      simpa only [Finset.sum_singleton,B] using HH
    rw [show ‖a n‖^2*r^(2*n)=(‖a n‖*r^n)*(‖a n‖*r^n) by rw [Nat.mul_comm 2 n,pow_mul];ring]
    exact mul_le_mul_of_nonneg_right hTerm (by positivity)
  have hFin:Tendsto (fun N=>∑n∈Finset.range N,‖a n‖^2*r^(2*n)) atTop
      (𝓝 (∑'n:ℕ,‖a n‖^2*r^(2*n))):=hSeq.hasSum.tendsto_sum_nat
  have hEq:∀N,circleAverage (fun z=>‖p N z‖^2) 0 r=∑n∈Finset.range N,‖a n‖^2*r^(2*n):=
    fun N=>hardyPolynomial_radial_parseval a N hr
  simp_rw [hEq] at hMean
  exact (tendsto_nhds_unique hMean hFin)

theorem hardyScalar_radial_energy (a:ScalarHardy){r:ℝ}(hr:0<r)(hr1:r<1):
    circleAverage (fun z=>‖hardyScalarFun a z‖^2) 0 r≤‖a‖^2:=by
  simp_rw [hardyScalar_tsum]
  rw [hardy_radial_parseval_of_summable (fun n=>a n) hr (hardyScalar_summable_norm a hr.le hr1)]
  have H:‖a‖^2=∑'n:ℕ,‖a n‖^2:=by
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) a
  rw [H]
  have hS:Summable (fun n:ℕ=>‖a n‖^2):=by
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp a).summable (by norm_num:0 < (2:ℝ≥0∞).toReal)
  have hTerm:∀n:ℕ,‖a n‖^2*r^(2*n)≤‖a n‖^2:=by
    intro n
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.le hr1.le)
  have hSmall:Summable (fun n:ℕ=>‖a n‖^2*r^(2*n)):=
    Summable.of_nonneg_of_le (fun _=>by positivity) hTerm hS
  exact hSmall.tsum_le_tsum hTerm hS
end
end R157
