import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
namespace R157
open Set Filter
open scoped ENNReal Topology BigOperators InnerProductSpace ComplexConjugate lp
noncomputable section
set_option maxHeartbeats 1000000
variable {E F:Type*}
variable [NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][InnerProductSpace ℂ F][CompleteSpace F]

abbrev HardySeq (E:Type*)[NormedAddCommGroup E]:=ℓ²(ℕ,E)

/-- Actual one-sided vector-Hardy chain: the bounded operator has the
literal lower-triangular coefficient column, not an assumed analytic
norm identity. -/
def ToeplitzColumns (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F):Prop:=
  ∀i j:ℕ,∀v:E, T (lp.single 2 j v) i=if j ≤ i then P (i-j) v else 0

lemma toeplitz_adjoint_rows (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T)(i j:ℕ)(v:F):
    (T.adjoint (lp.single 2 i v)) j=if j ≤ i then (P (i-j)).adjoint v else 0:=by
  apply ext_inner_right ℂ
  intro w
  rw [←lp.inner_single_right,ContinuousLinearMap.adjoint_inner_left,lp.inner_single_left,hT]
  split_ifs
  · exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  · rw [inner_zero_right,inner_zero_left]

lemma hardy_norm_sq (f:HardySeq E):‖f‖^2=∑' j:ℕ,‖f j‖^2:=by
  simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) f
lemma hardy_sq_summable (f:HardySeq E):Summable (fun j:ℕ=>‖f j‖^2):=by
  simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)

/-- Any Parseval one-sided chain has only the constant coefficient:
the first row already spends all the analysis norm. For row j, the
orthogonal entries at j and 0 force the j-th coefficient to vanish.
This avoids all complex-analytic factorization assumptions. -/
theorem actual_parseval_toeplitz_constant (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T)(hIso:∀y:HardySeq F,‖T.adjoint y‖=‖y‖):
    (∀v:F,‖(P 0).adjoint v‖=‖v‖) ∧ (∀n:ℕ,0<n→P n=0):=by
  have hFirst:∀v:F,T.adjoint (lp.single 2 0 v)=lp.single 2 0 ((P 0).adjoint v):=by
    intro v
    apply lp.ext
    funext j
    rw [toeplitz_adjoint_rows P T hT]
    by_cases hj:j=0
    · subst j;simp [lp.single_apply_self]
    · have hnot:¬j ≤ 0:=by omega
      rw [if_neg hnot]
      rw [lp.single_apply_ne _ _ _ hj]
  have h0:∀v:F,‖(P 0).adjoint v‖=‖v‖:=by
    intro v
    have H:=hIso (lp.single 2 0 v)
    rw [hFirst,lp.norm_single (by norm_num),lp.norm_single (by norm_num)] at H
    exact H
  refine ⟨h0,?_⟩
  intro n hn
  have hAdj:(P n).adjoint=0:=by
    apply ContinuousLinearMap.ext
    intro v
    let a:=T.adjoint (lp.single 2 n v)
    have hJ:a n=(P 0).adjoint v:=by
      unfold a
      rw [toeplitz_adjoint_rows P T hT,if_pos le_rfl,Nat.sub_self]
    have hN:a 0=(P n).adjoint v:=by
      unfold a
      rw [toeplitz_adjoint_rows P T hT,if_pos (Nat.zero_le _),Nat.sub_zero]
    have H:=(hardy_sq_summable a).sum_le_tsum ({0,n}:Finset ℕ) (fun _ _=>sq_nonneg _)
    rw [Finset.sum_insert (by simpa using hn.ne),Finset.sum_singleton,hN,hJ,h0,←hardy_norm_sq] at H
    change _ ≤ ‖T.adjoint (lp.single 2 n v)‖^2 at H
    rw [hIso,lp.norm_single (by norm_num)] at H
    change (P n).adjoint v=0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((P n).adjoint v)])
  rw [←ContinuousLinearMap.adjoint_adjoint (P n),hAdj, map_zero]
end
end R157
