import R248.ActualUniformFinish
import R248.ActualCubeSharpLower
import R248.ActualBallLowerFinal

/-! The complete dimensional combination of the two actual endpoint
receivers. Only the explicitly referenced physical ball upper theorem
is supplied at final assignment. -/
namespace R248.Actual
open Real MeasureTheory Filter
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def ballLowerCoeff:ℝ:=sphereDensityConst*Real.pi*sharpLowerCoeff/8

theorem ballLowerCoeff_pos:0<ballLowerCoeff:=by
  unfold ballLowerCoeff
  exact div_pos (mul_pos (mul_pos sphereDensityConst_pos Real.pi_pos) sharpLowerCoeff_pos) (by norm_num)

theorem cube_lower_eventually:
    ∀ᶠ d:ℕ in atTop,∀ hd:0<d,∀ p:OscExponent,
      ENNReal.ofReal (cubeLowerCoeff*Real.sqrt (Real.log ((d:ℝ)+2)))≤fullRieszNorm hd .cube p ⟨0,hd⟩:=by
  filter_upwards [shell_large_error_absorb 2309 (by norm_num)] with d h
  intro hd p
  cases d with
  | zero=> omega
  | succ n=> exact cube_full_scalar_large_lower h.1 h.2.1 h.2.2 p

theorem paper_R248_assemble (C:ℝ) (hC:0<C)
    (hBallU:∀ d:ℕ,(hd:0<d)→3≤d→∀ p:OscExponent,
      fullRieszVectorNorm hd .ball p≤ENNReal.ofReal (C*Real.sqrt (Real.log ((d:ℝ)+2)))):
    ∃ c C':ℝ,0<c ∧ 0<C' ∧ ∀ d:ℕ,(hd:0<d)→∀ b p,
      ENNReal.ofReal (c*Real.sqrt (Real.log ((d:ℝ)+2)))≤fullRieszNorm hd b p ⟨0,hd⟩ ∧
      fullRieszNorm hd b p ⟨0,hd⟩≤fullRieszVectorNorm hd b p ∧
      fullRieszVectorNorm hd b p≤ENNReal.ofReal (C'*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  let c:=min cubeLowerCoeff ballLowerCoeff
  let U:=max cubeUpperUniversal C
  apply finish_uniform_actual_bounds c U (lt_min cubeLowerCoeff_pos ballLowerCoeff_pos) (hC.trans_le (le_max_right _ _))
  filter_upwards [cube_lower_eventually,ball_lower_eventually,eventually_ge_atTop (3:ℕ)] with d hc hb hd3
  intro hd b p
  cases b with
  | ball=>
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))).trans (hb hd p),
      (hBallU d hd hd3 p).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))⟩
  | cube=>
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))).trans (hc hd p),
      (cube_full_vector_sharp_upper hd p).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))⟩

end
end R248.Actual
