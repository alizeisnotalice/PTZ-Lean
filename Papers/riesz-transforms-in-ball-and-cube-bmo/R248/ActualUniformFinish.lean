import R248.ActualLowerFallback
import R248.ActualCubeFull
import R248.ActualShellLargeDimension

/-! Finite initial-segment absorption, once the actual sharp large-d
bounds are proved. Both endpoints below use the genuine norm. -/
namespace R248.Actual
open Real MeasureTheory Filter
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem sharp_log_sqrt_pos (d:ℕ):0<Real.sqrt (Real.log ((d:ℝ)+2)):=
  Real.sqrt_pos.2 (Real.log_pos (by linarith [show (0:ℝ)≤d from Nat.cast_nonneg d]))

theorem fixedDim_full_vector_upper {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent):
    fullRieszVectorNorm hd b p≤ENNReal.ofReal (max 1 (fixedDimRieszBound d)):=by
  apply full_vector_of_truncated_two_bound hd b p (zero_le_one.trans (le_max_left _ _))
  exact (fixedDim_truncated_vector_bound hd b .two).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem fixedDim_full_scalar_finite {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent) (j:Fin d):
    fullRieszNorm hd b p j<∞:=
  ((full_scalar_le_vector hd b p j).trans (fixedDim_full_vector_upper hd b p)).trans_lt ENNReal.ofReal_lt_top

def fixedDimLowerCoeff {d:ℕ} (hd:0<d):ℝ:=
    (min (min (fullRieszNorm hd .ball .one ⟨0,hd⟩).toReal (fullRieszNorm hd .ball .two ⟨0,hd⟩).toReal)
      (min (fullRieszNorm hd .cube .one ⟨0,hd⟩).toReal (fullRieszNorm hd .cube .two ⟨0,hd⟩).toReal))/
      Real.sqrt (Real.log ((d:ℝ)+2))

theorem fixedDimLowerCoeff_pos {d:ℕ} (hd:0<d):0<fixedDimLowerCoeff hd:=by
  unfold fixedDimLowerCoeff
  have h (b:GeometricBasis) (p:OscExponent):0<(fullRieszNorm hd b p ⟨0,hd⟩).toReal:=
    ENNReal.toReal_pos (fixedDim_full_scalar_pos hd b p _).ne' (fixedDim_full_scalar_finite hd b p _).ne
  exact div_pos (lt_min (lt_min (h .ball .one) (h .ball .two)) (lt_min (h .cube .one) (h .cube .two))) (sharp_log_sqrt_pos d)

theorem fixedDimLowerCoeff_bound {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent):
    ENNReal.ofReal (fixedDimLowerCoeff hd*Real.sqrt (Real.log ((d:ℝ)+2)))≤fullRieszNorm hd b p ⟨0,hd⟩:=by
  have h:=fixedDim_full_scalar_finite hd b p ⟨0,hd⟩
  rw [←ENNReal.ofReal_toReal h.ne]
  apply ENNReal.ofReal_le_ofReal
  unfold fixedDimLowerCoeff
  rw [div_mul_cancel₀ _ (sharp_log_sqrt_pos d).ne']
  cases b <;> cases p
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

def fixedDimUpperCoeff (d:ℕ):ℝ:=
    max 1 (fixedDimRieszBound d)/Real.sqrt (Real.log ((d:ℝ)+2))

theorem fixedDimUpperCoeff_pos (d:ℕ):0<fixedDimUpperCoeff d:=
  div_pos (zero_lt_one.trans_le (le_max_left _ _)) (sharp_log_sqrt_pos d)

theorem fixedDimUpperCoeff_bound {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent):
    fullRieszVectorNorm hd b p≤ENNReal.ofReal (fixedDimUpperCoeff d*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  unfold fixedDimUpperCoeff
  rw [div_mul_cancel₀ _ (sharp_log_sqrt_pos d).ne']
  exact fixedDim_full_vector_upper hd b p

theorem finite_initial_dim_bounds (D:ℕ):
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ d:ℕ,(hd:0<d)→d≤D→∀ b p,
      ENNReal.ofReal (c*Real.sqrt (Real.log ((d:ℝ)+2)))≤fullRieszNorm hd b p ⟨0,hd⟩ ∧
      fullRieszVectorNorm hd b p≤ENNReal.ofReal (C*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  induction D with
  | zero=>exact ⟨1,1,by norm_num,by norm_num,fun d hd hD=>by omega⟩
  | succ D ih=>
    obtain ⟨c,C,hc,hC,hB⟩:=ih
    have hd':0<D+1:=by omega
    let c':=fixedDimLowerCoeff hd'
    let C':=fixedDimUpperCoeff (D+1)
    refine ⟨min c c',max C C',lt_min hc (fixedDimLowerCoeff_pos hd'),
      hC.trans_le (le_max_left _ _),?_⟩
    intro d hd hD b p
    by_cases h:d≤D
    · obtain ⟨hl,hu⟩:=hB d hd h b p
      exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))).trans hl,
        hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))⟩
    · have he:d=D+1:=by omega
      subst d
      exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))).trans
        (fixedDimLowerCoeff_bound hd b p),
        (fixedDimUpperCoeff_bound hd b p).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))⟩

theorem finish_uniform_actual_bounds (c C:ℝ) (hc:0<c) (hC:0<C)
    (h:∀ᶠ d:ℕ in atTop,∀ (hd:0<d) (b:GeometricBasis) (p:OscExponent),
      ENNReal.ofReal (c*Real.sqrt (Real.log ((d:ℝ)+2)))≤fullRieszNorm hd b p ⟨0,hd⟩ ∧
      fullRieszVectorNorm hd b p≤ENNReal.ofReal (C*Real.sqrt (Real.log ((d:ℝ)+2)))):
    ∃ c' C':ℝ,0<c' ∧ 0<C' ∧ ∀ d:ℕ,(hd:0<d)→∀ b p,
      ENNReal.ofReal (c'*Real.sqrt (Real.log ((d:ℝ)+2)))≤fullRieszNorm hd b p ⟨0,hd⟩ ∧
      fullRieszNorm hd b p ⟨0,hd⟩≤fullRieszVectorNorm hd b p ∧
      fullRieszVectorNorm hd b p≤ENNReal.ofReal (C'*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  obtain ⟨D,hD⟩:=eventually_atTop.1 h
  obtain ⟨a,B,ha,hB,hSmall⟩:=finite_initial_dim_bounds D
  refine ⟨min c a,max C B,lt_min hc ha,hC.trans_le (le_max_left _ _),?_⟩
  intro d hd b p
  by_cases hLarge:D≤d
  · obtain ⟨hl,hu⟩:=hD d hLarge hd b p
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))).trans hl,
      full_scalar_le_vector hd b p _,hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))⟩
  · obtain ⟨hl,hu⟩:=hSmall d hd (by omega) b p
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))).trans hl,
      full_scalar_le_vector hd b p _,hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))⟩

end
end R248.Actual
