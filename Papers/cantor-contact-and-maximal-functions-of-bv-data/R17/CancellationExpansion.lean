import R17.MultiscaleCancellation
import R17.DirectionTransition

namespace R17
open MeasureTheory Set Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Literal matrix composition of consecutive parent interpolation
coefficients, with identity at equal levels (reverse indexing). -/
def composedCoeff (w:ℕ→I→I→ℝ):ℕ→ℕ→I→I→ℝ
  | 0,l,p,q=>if l=0 then pointMass p q else 0
  | k+1,l,p,q=>if l=k+1 then pointMass p q else ∑t,w k p t*composedCoeff w k l t q

lemma composedCoeff_same (w:ℕ→I→I→ℝ) (k:ℕ) (p q:I):
    composedCoeff w k k p q=pointMass p q:=by cases k <;> simp [composedCoeff]

lemma composedCoeff_succ {w:ℕ→I→I→ℝ} {k l:ℕ} (hl:l≤k) (p q:I):
    composedCoeff w (k+1) l p q=∑t,w k p t*composedCoeff w k l t q:=by
  rw [composedCoeff,if_neg (by omega)]

lemma composedCoeff_nonneg (w:ℕ→I→I→ℝ) (hw:∀k p q,0≤w k p q):
    ∀k l p q,0≤composedCoeff w k l p q:=by
  intro k
  induction k with
  | zero =>
    intro l p q
    unfold composedCoeff
    split_ifs
    · exact pointMass_nonneg _ _
    · norm_num
  | succ k ih =>
    intro l p q
    rw [composedCoeff]
    split_ifs
    · exact pointMass_nonneg _ _
    · exact sum_nonneg fun t _=>mul_nonneg (hw k p t) (ih l t q)

lemma pointMass_column (q:I):(∑p,pointMass p q)=1:=by
  simp [pointMass,eq_comm]

lemma composedCoeff_column (w:ℕ→I→I→ℝ) (hc:∀k q,∑p,w k p q=1):
    ∀k l,l≤k→∀q,(∑p,composedCoeff w k l p q)=1:=by
  intro k
  induction k with
  | zero =>
    intro l hl q
    have h:l=0:=by omega
    subst l
    simp_rw [composedCoeff_same,pointMass_column]
  | succ k ih =>
    intro l hl q
    by_cases he:l=k+1
    · subst l
      simp_rw [composedCoeff_same,pointMass_column]
    · have h:l≤k:=by omega
      simp_rw [composedCoeff_succ h]
      rw [sum_comm]
      simp_rw [←sum_mul,hc,one_mul]
      exact ih l h q

lemma composedCoeff_identity_apply (w:ℕ→I→I→ℝ) (k:ℕ) (f:I→ℝ) (p:I):
    (∑q,composedCoeff w k k p q*f q)=f p:=by
  simp_rw [composedCoeff_same,pointMass,ite_mul,one_mul,zero_mul]
  simp

/-- Exact source decomposition through every descendant error:
the raw transported signed density at level k equals its one-sign
residual plus every earlier actual zero-mass density with the
true composed refinement coefficient. -/
theorem full_cancellation_expansion (w:ℕ→I→I→ℝ) (f₀:I→ActualDensity μ):
    ∀k p y,(rawMultiscaleDensity μ w f₀ k p).val y=
      (cancellationResidual μ w f₀ k p).val y+
        ∑l∈range (k+1),∑q,composedCoeff w k l p q*(cancellationError μ w f₀ l q).val y := by
  intro k
  induction k with
  | zero =>
    intro p y
    rw [sum_range_succ,sum_range_zero,zero_add,composedCoeff_identity_apply]
    exact ((actualDensitySplit μ (f₀ p)).split y).symm
  | succ k ih =>
    intro p y
    rw [sum_range_succ,composedCoeff_identity_apply]
    have Hsplit: (cancellationResidual μ w f₀ (k+1) p).val y+
      (cancellationError μ w f₀ (k+1) p).val y=
        (cancellationInput μ w f₀ (k+1) p).val y:=(actualDensitySplit μ _).split y
    have Hraw:(rawMultiscaleDensity μ w f₀ (k+1) p).val y=
      ∑t,w k p t*(rawMultiscaleDensity μ w f₀ k t).val y:=rfl
    rw [Hraw]
    simp_rw [ih,mul_add,sum_add_distrib]
    change (cancellationInput μ w f₀ (k+1) p).val y+
      (∑t,w k p t*(∑l∈range (k+1),∑q,composedCoeff w k l t q*(cancellationError μ w f₀ l q).val y)) = _
    rw [←Hsplit]
    have H :
      (∑t,w k p t*(∑l∈range (k+1),∑q,composedCoeff w k l t q*(cancellationError μ w f₀ l q).val y))=
       ∑l∈range (k+1),∑q,composedCoeff w (k+1) l p q*(cancellationError μ w f₀ l q).val y := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      have hle:l≤k:=by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hl
      rw [composedCoeff_succ hle,sum_mul]
      apply sum_congr rfl
      intro t _
      ring
    rw [H]
    ring

end
end R17
