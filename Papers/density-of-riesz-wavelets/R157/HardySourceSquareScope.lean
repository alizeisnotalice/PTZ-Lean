import R157.HardySharpRieszBounds
import R157.HardyParsevalScope
namespace R157
open Set Filter Function MeasureTheory
open scoped ENNReal lp InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
variable {d m n:ℕ}{A:Aut (d+1)}

/-- True physical frame in the original translation sign, rather
than an abstract operator on an unconnected formal chain. -/
def SourceHardyFrame (R:SourceReferenceMultiwavelet A m)(P:HardyMatrixData m n):Prop:=
  ∃S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1),
    (∀u:MultiIndex (d+1) n,S (lp.single 2 u 1)=
      actualSpatialAffine A u.1.1 (-u.1.2) (sourceHardyGenerator R P u.2))∧Surjective S

theorem sourceHardyFrame_iff (R:SourceReferenceMultiwavelet A m)(P:HardyMatrixData m n):
    SourceHardyFrame R P↔
    ∃S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1),
      HardyPhysicalSynthesis (plusReferenceFromSource R) P S∧Surjective S:=by
  classical
  let E:=lpReindex (E:=ℂ) (multiNegateIndex (d+1) n)
  constructor <;> rintro ⟨S,hS,hSurj⟩
  · refine ⟨S.comp E.toLinearIsometry.toContinuousLinearMap,?_ ,hSurj.comp E.surjective⟩
    intro u
    change S (E (lp.single 2 u 1))=_
    rw [lpReindex_single,hS]
    rcases u with ⟨⟨i,k⟩,β⟩
    simp [E,multiNegateIndex,sourceHardyGenerator]
  · refine ⟨S.comp E.toLinearIsometry.toContinuousLinearMap,?_ ,hSurj.comp E.surjective⟩
    intro u
    change S (E (lp.single 2 u 1))=_
    rw [lpReindex_single,hS]
    rfl

/-- Exact row lower bound and the original matrix semidefinite
condition, with lambda=c² and actual operator on the concrete
finite vector channel. -/
theorem actual_row_lower_iff_positive (P:VChannel n→L[ℂ]VChannel m){c:ℝ}(hc:0 ≤ c):
    (∀v:VChannel m,c*‖v‖≤‖P.adjoint v‖)↔
      (P.comp P.adjoint-((c^2:ℝ):ℂ)•(1:VChannel m→L[ℂ]VChannel m)).IsPositive:=by
  let B:=P.comp P.adjoint-((c^2:ℝ):ℂ)•(1:VChannel m→L[ℂ]VChannel m)
  have hAdj:IsSelfAdjoint B:=by
    change star B=B
    unfold B
    rw [star_sub,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint,star_smul,star_one]
    have h:star ((c^2:ℝ):ℂ)=((c^2:ℝ):ℂ):=by
      change conj ((c^2:ℝ):ℂ)=_
      exact Complex.conj_ofReal _
    rw [h]
  have hEq:∀v:VChannel m,(inner ℂ (B v) v).re=‖P.adjoint v‖^2-c^2*‖v‖^2:=by
    intro v
    unfold B
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_sub_left,←ContinuousLinearMap.adjoint_inner_right,
      inner_smul_left,Complex.conj_ofReal,Complex.sub_re,Complex.mul_re]
    simp only [inner_self_eq_norm_sq_to_K,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change (((‖P.adjoint v‖:ℝ):ℂ)^2).re-c^2*(((‖v‖:ℝ):ℂ)^2).re=_
    simp only [←Complex.ofReal_pow,Complex.ofReal_re]
  constructor
  · intro h
    apply ContinuousLinearMap.isPositive_def'.2
    refine ⟨hAdj,fun v=>?_⟩
    change 0≤(inner ℂ (B v) v).re
    rw [hEq]
    have H:=pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) (h v) 2
    rw [mul_pow] at H
    exact sub_nonneg.mpr H
  · intro h v
    have H:= (ContinuousLinearMap.isPositive_def'.1 h).2 v
    change 0≤(inner ℂ (B v) v).re at H
    rw [hEq] at H
    apply (sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)).1
    rw [mul_pow]
    exact sub_nonneg.mp H

/-- Literal square scope of source Thm6.1. Frame=square Riesz basis
and the bounded analytic row condition in its source sign. This
does not claim the unresolved general rectangular Corona sufficiency. -/
theorem actual_source_square_Hardy_criterion (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m m):
    (SourceHardyFrame R P↔
      ∃C lam:ℝ,0 ≤ C∧0<lam∧(∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤C)∧
      (∀z:ℂ,‖z‖ < 1 →
        let B:=hardySymbol P.coeff z
        (B.comp B.adjoint-(lam:ℂ)•(1:VChannel m→L[ℂ]VChannel m)).IsPositive))∧
    (SourceHardyFrame R P↔SourceRieszMultiwavelet A (sourceHardyGenerator R P)):=by
  have H:=actual_square_Hardy_criterion M hA hexp (plusReferenceFromSource R) P
  rw [sourceHardyFrame_iff]
  have hEquiv:(∃C c:ℝ,0≤C∧0<c∧(∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤C)∧
        (∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,c*‖v‖≤‖(hardySymbol P.coeff z).adjoint v‖))↔
      ∃C lam:ℝ,0≤C∧0<lam∧(∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤C)∧
        (∀z:ℂ,‖z‖ < 1 → 
          let B:=hardySymbol P.coeff z
          (B.comp B.adjoint-(lam:ℂ)•(1:VChannel m→L[ℂ]VChannel m)).IsPositive):=by
    constructor
    · rintro ⟨C,c,hC,hc,hNorm,hRow⟩
      exact ⟨C,c^2,hC,sq_pos_of_pos hc,hNorm,fun z hz=>
        (actual_row_lower_iff_positive _ hc.le).1 (hRow z hz)⟩
    · rintro ⟨C,lam,hC,hlam,hNorm,hRow⟩
      refine ⟨C,Real.sqrt lam,hC,Real.sqrt_pos.mpr hlam,hNorm,fun z hz=>?_⟩
      apply (actual_row_lower_iff_positive _ (Real.sqrt_nonneg lam)).2
      rw [Real.sq_sqrt hlam.le]
      exact hRow z hz
  exact ⟨H.1.trans hEquiv,H.2.trans (actual_multi_source_sign_equiv A _).symm⟩
end
end R157
