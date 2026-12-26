import R157.CoronaPolynomialTarget
namespace R157
open Set Filter Metric Complex MeasureTheory
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 600000
local instance coronaPositivePeriodPos:Fact (0<2*Real.pi):=⟨by positivity⟩

/-- A genuine analytic multiplier on the positive H² half of the
actual Haar Fourier basis preserves this half and implements literal
finite convolution with the actual coefficients. -/
theorem corona_actual_positive_multiplier {F:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall 0 1))
    (C:ℝ)(hC:0 ≤ C)(hB:∀z∈closedBall (0:ℂ) 1,‖F z‖≤C)
    (a:ℕ→ℂ)(ha:Summable (fun j=>‖a j‖))
    (hEq:EqOn F (fun z=>∑'j,a j*z^j) (closedBall 0 1))
    (b:CoronaHardySeq):
    ∃g:CoronaHardySeq,coronaPositiveBoundary g=
       coronaBoundaryCLM (coronaAnalyticBoundary hF C hC hB) (coronaPositiveBoundary b)∧
       (∀k,g k=∑j∈Finset.range (k+1),a j*b (k-j))∧
       ‖g‖≤C*‖b‖:=by
  let G:=coronaBoundaryCLM (coronaAnalyticBoundary hF C hC hB) (coronaPositiveBoundary b)
  have hNeg:∀k:ℕ,fourierCoeff G (coronaNegativeIndex k)=0:=by
    intro k
    change fourierCoeff (coronaBoundaryCLM (coronaAnalyticBoundary hF C hC hB)
      (coronaPositiveBoundary b)) (coronaNegativeIndex k)=0
    rw [corona_analytic_fourier_product hF C hC hB a ha hEq]
    have hI:∀j:ℕ,coronaNegativeIndex k-(j:ℤ)=coronaNegativeIndex (k+j):=by
      intro j;simp only [coronaNegativeIndex_apply,Nat.cast_add];ring
    simp_rw [hI,coronaPositiveBoundary_negative,mul_zero,tsum_zero]
  obtain ⟨g,hg₁,hg₂⟩:=coronaPositiveBoundary_of_negative_zero G hNeg
  refine ⟨g,hg₁,?_ ,?_⟩
  · intro k
    rw [←coronaPositiveBoundary_coefficient g k,hg₁]
    exact corona_positive_product_coefficient hF C hC hB a ha hEq b k
  · rw [hg₂]
    exact (coronaBoundaryCLM_norm _ _).trans_eq (by
      rw [coronaPositiveBoundary_norm];rfl)

/-- Actual finite sum and scalar action on the positive-boundary
embedding. This is the true L² Fourier synthesis linearity. -/
lemma coronaPositiveBoundary_sum {I:Type*}[Fintype I](x:I→CoronaHardySeq):
    coronaPositiveBoundary (∑i,x i)=∑i,coronaPositiveBoundary (x i):=by
  unfold coronaPositiveBoundary
  rw [map_sum,map_sum]
lemma coronaPositiveBoundary_smul (a:ℂ)(x:CoronaHardySeq):
    coronaPositiveBoundary (a•x)=a•coronaPositiveBoundary x:=by
  unfold coronaPositiveBoundary
  rw [map_smul,map_smul]

/-- Actual row polynomial coefficient equation implies literal Haar L²
equation, because each corrected summand has no negative frequencies
and because the positive Fourier coefficients agree. -/
theorem corona_row_actual_boundary_eq {n:ℕ}
    (F:Fin n→ℂ→ℂ)(hF:∀i,ContinuousOn (F i) (closedBall 0 1))
    (C:ℝ)(hC:0 ≤ C)(hB:∀i z,z∈closedBall (0:ℂ) 1→‖F i z‖≤C)
    (a:Fin n→ℕ→ℂ)(ha:∀i,Summable (fun j=>‖a i j‖))
    (hEq:∀i,EqOn (F i) (fun z=>∑'j,a i j*z^j) (closedBall 0 1))
    (b:Fin n→CoronaHardySeq)(p:CoronaHardySeq)
    (hConvolution:∀k:ℕ,∑i:Fin n,∑j∈Finset.range (k+1),a i j*b i (k-j)=p k):
    (∑i:Fin n,coronaBoundaryCLM (coronaAnalyticBoundary (hF i) C hC (hB i))
      (coronaPositiveBoundary (b i)))=coronaPositiveBoundary p:=by
  obtain ⟨g,hg⟩:=Classical.skolem.mp (fun i=>corona_actual_positive_multiplier (hF i) C hC (hB i)
      (a i) (ha i) (hEq i) (b i))
  have hG:∀i,coronaBoundaryCLM (coronaAnalyticBoundary (hF i) C hC (hB i))
      (coronaPositiveBoundary (b i))=coronaPositiveBoundary (g i):=fun i=>(hg i).1.symm
  simp_rw [hG,←coronaPositiveBoundary_sum]
  have H:∑i:Fin n,g i=p:=by
    apply lp.ext;funext k
    rw [lp.coeFn_sum,Finset.sum_apply]
    simp only [(show ∀i:Fin n, g i k=∑j∈Finset.range (k+1),a i j*b i (k-j) from
      fun i=>(hg i).2.1 k)]
    exact hConvolution k
  rw [H]
end
end R157
