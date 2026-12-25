import R248.ActualPaperAssembly
import R248.ActualBallAtomEndpoint
import R248.ActualLinftyNorm
namespace R248.Actual
open Real MeasureTheory Filter
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- R248 Theorem 1.1: actual all-dimensional Euclidean-ball and
axis-parallel-cube Riesz scalar and vector endpoint oscillations. -/
theorem paper_R248_main_unconditional :
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ d:ℕ,(hd:0<d)→∀ b p,
      ENNReal.ofReal (c*Real.sqrt (Real.log ((d:ℝ)+2)))≤fullRieszNorm hd b p ⟨0,hd⟩ ∧
      fullRieszNorm hd b p ⟨0,hd⟩≤fullRieszVectorNorm hd b p ∧
      fullRieszVectorNorm hd b p≤ENNReal.ofReal (C*Real.sqrt (Real.log ((d:ℝ)+2))):=
  paper_R248_assemble 602 (by norm_num) (fun d hd hd3 p=>ball_full_vector_sharp_upper hd3 p)

/-- The same theorem stated on the actual Mathlib L∞ quotient-space
unit ball, with arbitrary bounded data modulo constants. -/
theorem paper_R248_actual_Linfty :
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ d:ℕ,(hd:0<d)→∀ b p,
      ENNReal.ofReal (c*Real.sqrt (Real.log ((d:ℝ)+2)))≤fullRieszLinftyNorm hd b p ⟨0,hd⟩ ∧
      fullRieszLinftyNorm hd b p ⟨0,hd⟩≤fullRieszLinftyVectorNorm hd b p ∧
      fullRieszLinftyVectorNorm hd b p≤ENNReal.ofReal (C*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  obtain ⟨c,C,hc,hC,h⟩:=paper_R248_main_unconditional
  refine ⟨c,C,hc,hC,?_⟩
  intro d hd b p
  rw [fullRieszLinftyNorm_eq,fullRieszLinftyVectorNorm_eq]
  exact h d hd b p

#print axioms paper_R248_main_unconditional
#print axioms paper_R248_actual_Linfty
end
end R248.Actual
