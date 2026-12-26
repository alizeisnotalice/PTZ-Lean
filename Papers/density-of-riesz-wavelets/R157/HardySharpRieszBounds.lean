import R157.HardyChainNormSharp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace R157
open Set Filter Metric
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 1100000
variable {E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
variable [NormedAddCommGroup F][NormedSpace ℂ F]

/-- Squared upper Riesz coefficient is exactly the squared synthesis
operator norm, not merely a valid nonoptimal constant. -/
theorem actual_squared_operator_upper_iff (S:E→L[ℂ]F){B:ℝ}(hB:0 ≤ B):
    (∀x:E,‖S x‖^2 ≤ B*‖x‖^2) ↔ ‖S‖^2 ≤ B:=by
  constructor
  · intro h
    have H:‖S‖ ≤ Real.sqrt B:=by
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro x
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
      rw [mul_pow,Real.sq_sqrt hB]
      exact h x
    exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans_eq (Real.sq_sqrt hB)
  · intro h x
    exact ((pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm x) 2).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right h (sq_nonneg _))

/-- For a genuine bounded invertible synthesis, the optimal squared
lower coefficient is the reciprocal of the squared inverse norm. -/
theorem actual_squared_operator_lower_iff (S:E→L[ℂ]F)(T:F→L[ℂ]E)
    (hST:∀y,S (T y)=y)(hTS:∀x,T (S x)=x)(hT:0<‖T‖){A:ℝ}(hA:0 ≤ A):
    (∀x:E,A*‖x‖^2 ≤ ‖S x‖^2) ↔ A ≤ (‖T‖^2)⁻¹:=by
  have hT2:0<‖T‖^2:=sq_pos_of_pos hT
  constructor
  · intro h
    by_cases h0:A=0
    · simp [h0,inv_nonneg.mpr hT2.le]
    have hAp:0<A:=lt_of_le_of_ne hA (Ne.symm h0)
    have hRoot:0<Real.sqrt A:=Real.sqrt_pos.2 hAp
    have hBound:‖T‖ ≤ (Real.sqrt A)⁻¹:=by
      apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hRoot.le)
      intro y
      have H:=h (T y)
      rw [hST] at H
      have hV:Real.sqrt A*‖T y‖ ≤ ‖y‖:=by
        apply (sq_le_sq₀ (mul_nonneg hRoot.le (norm_nonneg _)) (norm_nonneg _)).1
        rw [mul_pow,Real.sq_sqrt hA]
        exact H
      rw [←div_eq_inv_mul]
      exact (le_div_iff₀ hRoot).2 (by simpa [mul_comm] using hV)
    have hProd:Real.sqrt A*‖T‖ ≤ 1:=by
      refine (mul_le_mul_of_nonneg_left hBound hRoot.le).trans_eq ?_
      exact mul_inv_cancel₀ hRoot.ne'
    have H: A*‖T‖^2 ≤ 1:=by
      have H:=pow_le_pow_left₀ (mul_nonneg hRoot.le (norm_nonneg _)) hProd 2
      rwa [mul_pow,Real.sq_sqrt hA,one_pow] at H
    rw [←one_div,le_div_iff₀ hT2]
    exact H
  · intro h x
    have hX:‖x‖ ≤ ‖T‖*‖S x‖:=by simpa only [hTS] using T.le_opNorm (S x)
    have hSquare:‖x‖^2 ≤ ‖T‖^2*‖S x‖^2:=
      (pow_le_pow_left₀ (norm_nonneg _) hX 2).trans_eq (by ring)
    have hBudget:A*‖T‖^2 ≤ 1:=by
      rw [←one_div,le_div_iff₀ hT2] at h
      exact h
    calc
      A*‖x‖^2 ≤ A*(‖T‖^2*‖S x‖^2):=mul_le_mul_of_nonneg_left hSquare hA
      _=(A*‖T‖^2)*‖S x‖^2:=by ring
      _ ≤ ‖S x‖^2:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hBudget (sq_nonneg _)
end
end R157
