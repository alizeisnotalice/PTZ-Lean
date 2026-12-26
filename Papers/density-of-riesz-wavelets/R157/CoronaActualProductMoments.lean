import R157.CoronaBoundaryMap
import R157.CoronaDiskUniformSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace R157
open Set Filter Metric Complex MeasureTheory
open scoped Topology ENNReal lp BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 600000
local instance coronaProductPeriodPos:Fact (0<2*Real.pi):=⟨by positivity⟩

/-- Actual L² boundary modulation formulas, proved by the genuine
normalized Haar integral (not an assumed Toeplitz representation). -/
theorem corona_analytic_fourier_product {F:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall 0 1))
    (C:ℝ)(hC:0 ≤ C)(hB:∀z∈closedBall (0:ℂ) 1,‖F z‖ ≤ C)
    (a:ℕ→ℂ)(ha:Summable (fun j=>‖a j‖))
    (hEq:EqOn F (fun z=>∑'j,a j*z^j) (closedBall 0 1))
    (v:CoronaL2)(n:ℤ):
    fourierCoeff (coronaBoundaryCLM (coronaAnalyticBoundary hF C hC hB) v) n=
      ∑'j:ℕ,a j*fourierCoeff v (n-(j:ℤ)):=by
  let L:=coronaBoundaryCLM (coronaAnalyticBoundary hF C hC hB) v
  have hAE:L=ᵐ[coronaHaar] fun t=>F (coronaCirclePoint t)*v t:=
    coronaBoundaryCLM_ae _ _
  have hCeq:=congrFun (fourierCoeff_congr_ae hAE) n
  change fourierCoeff L n=_
  rw [hCeq]
  let g:=fun j:ℕ=>fun t:CoronaCircle=>a j*
    (fourier ((j:ℤ)-n) t:ℂ)*v t
  have hV:Integrable (v:CoronaCircle→ℂ) coronaHaar:=(Lp.memLp v).integrable (by norm_num)
  have hInt:∀j,Integrable (g j) coronaHaar:=by
    intro j
    have H:Integrable (fun t:CoronaCircle=>fourier ((j:ℤ)-n) t • v t) coronaHaar:=hV.fourier_smul _
    unfold g
    simpa only [smul_eq_mul,mul_assoc] using H.const_mul (a j)
  have hN:∀j t,‖g j t‖=‖a j‖*‖v t‖:=by
    intro j t
    unfold g
    rw [norm_mul,norm_mul,fourier_apply,Circle.norm_coe,mul_one]
  have hNS:Summable (fun j=>∫t:CoronaCircle,‖g j t‖ ∂coronaHaar):=by
    simp_rw [hN,integral_const_mul]
    exact Summable.mul_right _ ha
  have hSum:=integral_tsum_of_summable_integral_norm hInt hNS
  have hI:∀j, (∫t:CoronaCircle,g j t ∂coronaHaar)=a j*fourierCoeff v (n-(j:ℤ)):=by
    intro j
    unfold g fourierCoeff
    simp only [smul_eq_mul,neg_sub,mul_assoc,integral_const_mul]
  simp_rw [hI] at hSum
  rw [hSum]
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards [] with t
  have hOn:=hEq (coronaCirclePoint_mem t)
  change F (coronaCirclePoint t)=(∑'j:ℕ,a j*(coronaCirclePoint t)^j) at hOn
  rw [hOn]
  have hAbs:Summable (fun j=>‖a j*(coronaCirclePoint t)^j‖):=by
    simpa only [norm_mul,norm_pow,coronaCirclePoint_norm,one_pow,mul_one] using ha
  simp only [smul_eq_mul]
  rw [←mul_assoc,←hAbs.of_norm.tsum_mul_left,←((Summable.mul_left
    (fourier (-n) t:ℂ) hAbs.of_norm).tsum_mul_right)]
  apply tsum_congr
  intro j
  unfold g
  rw [←coronaFourier_nat_power,show (j:ℤ)-n=(-n)+(j:ℤ) by ring,fourier_add]
  ring

/-- Skew disk moments transfer to the actual negative Fourier
coefficients after multiplication by every genuine analytic factor.
Only the exact radius-one convergent Taylor coefficients and the
already-proved disk moment law are used. -/
theorem corona_negative_moment_product {F U:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall 0 1))(hU:ContinuousOn U (closedBall 0 1))
    (C D:ℝ)(hC:0 ≤ C)(hD:0 ≤ D)
    (hB:∀z∈closedBall (0:ℂ) 1,‖F z‖ ≤ C)
    (hUbound:∀z∈closedBall (0:ℂ) 1,‖U z‖ ≤ D)
    (a:ℕ→ℂ)(ha:Summable (fun j=>‖a j‖))
    (hEq:EqOn F (fun z=>∑'j,a j*z^j) (closedBall 0 1))
    (b:CoronaHardySeq)(hb:∀k,b k=coronaDiskIntegral (fun z=>U z*z^k))
    (k:ℕ):
    fourierCoeff (coronaBoundaryCLM (coronaAnalyticBoundary hF C hC hB)
      (coronaNegativeBoundary b)) (coronaNegativeIndex k)=
        coronaDiskIntegral (fun z=>F z*U z*z^k):=by
  rw [corona_analytic_fourier_product hF C hC hB a ha hEq]
  have hInd:∀j:ℕ,coronaNegativeIndex k-(j:ℤ)=coronaNegativeIndex (k+j):=by
    intro j;simp only [coronaNegativeIndex_apply,Nat.cast_add];ring
  simp_rw [hInd,coronaNegativeBoundary_coefficient,hb]
  have H:=coronaDiskIntegral_analytic_product_series a ha F (fun z=>U z*z^k)
    hF (hU.mul (continuousOn_id.pow k)) hEq hD
    (fun z hz=>by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz))).trans (hUbound z hz))
  have hE:(fun z=>F z*U z*z^k)=(fun z=>F z*(U z*z^k)):=by funext z;ring
  rw [hE,H]
  apply tsum_congr
  intro j
  apply congrArg (fun w:ℂ=>a j*w)
  have he:(fun z=>U z*z^(k+j))=(fun z=>z^j*(U z*z^k)):=by
    funext z;rw [pow_add];ring
  rw [he]

lemma coronaPositiveBoundary_coefficient (b:CoronaHardySeq)(n:ℕ):
    fourierCoeff (coronaPositiveBoundary b) (n:ℤ)=b n:=by
  rw [←fourierBasis_repr]
  change coronaFourierBasis.repr (coronaFourierBasis.repr.symm (lpInsert coronaPositiveIndex b)) _=_
  rw [LinearIsometryEquiv.apply_symm_apply]
  change lpInsert coronaPositiveIndex b (coronaPositiveIndex n)=b n
  exact lpInsert_at _ _ _
lemma coronaPositiveBoundary_negative (b:CoronaHardySeq)(n:ℕ):
    fourierCoeff (coronaPositiveBoundary b) (coronaNegativeIndex n)=0:=by
  rw [←fourierBasis_repr]
  change coronaFourierBasis.repr (coronaFourierBasis.repr.symm (lpInsert coronaPositiveIndex b)) _=_
  rw [LinearIsometryEquiv.apply_symm_apply,lpInsert_zero]
  rintro ⟨j,hj⟩
  change (j:ℤ)=-((n:ℤ)+1) at hj
  omega

/-- Actual positive Fourier convolution after multiplying an arbitrary
Hardy L² boundary class by an analytic absolutely summable Taylor
series. Exact finite coefficient convolution, even for non-polynomial
input b. -/
theorem corona_positive_product_coefficient {F:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall 0 1))
    (C:ℝ)(hC:0 ≤ C)(hB:∀z∈closedBall (0:ℂ) 1,‖F z‖ ≤ C)
    (a:ℕ→ℂ)(ha:Summable (fun j=>‖a j‖))
    (hEq:EqOn F (fun z=>∑'j,a j*z^j) (closedBall 0 1))
    (b:CoronaHardySeq)(k:ℕ):
    fourierCoeff (coronaBoundaryCLM (coronaAnalyticBoundary hF C hC hB)
      (coronaPositiveBoundary b)) (k:ℤ)=
      ∑j∈Finset.range (k+1),a j*b (k-j):=by
  rw [corona_analytic_fourier_product hF C hC hB a ha hEq]
  rw [tsum_eq_sum (s:=Finset.range (k+1))]
  · apply Finset.sum_congr rfl
    intro j hj
    have h:j ≤ k:=by have :=Finset.mem_range.mp hj;omega
    rw [show (k:ℤ)-(j:ℤ)=((k-j:ℕ):ℤ) by exact (Nat.cast_sub h).symm,
      coronaPositiveBoundary_coefficient]
  · intro j hj
    have h:k<j:=by
      have H:¬j<k+1:=fun h=>hj (Finset.mem_range.mpr h)
      omega
    have hEq:(k:ℤ)-(j:ℤ)=coronaNegativeIndex (j-k-1):=by
      rw [coronaNegativeIndex_apply];omega
    rw [hEq,coronaPositiveBoundary_negative,mul_zero]
end
end R157
