import R157.HardyParsevalCompletion
import R157.ActualPositiveSourceConvention
namespace R157
open Set Filter Function MeasureTheory
open scoped Topology ENNReal lp InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {d m n s:ℕ}{A:Aut (d+1)}

/-- The literal positive semidefinite defect formulation in the
manuscript equals the proved row-adjoint norm formulation. -/
theorem actual_row_contraction_iff_positive (B:VChannel n→L[ℂ]VChannel m):
    (∀v:VChannel m,‖B.adjoint v‖  ≤  ‖v‖) ↔ (1-B.comp B.adjoint).IsPositive:=by
  constructor
  · exact actual_row_defect_positive B
  · intro h v
    have H:0 ≤ (inner ℂ ((1-B.comp B.adjoint) v) v).re:=
      (ContinuousLinearMap.isPositive_def'.1 h).2 v
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.comp_apply,
      inner_sub_left,←ContinuousLinearMap.adjoint_inner_right B (B.adjoint v) v,Complex.sub_re] at H
    change 0 ≤ RCLike.re (inner ℂ v v)-RCLike.re (inner ℂ (B.adjoint v) (B.adjoint v)) at H
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at H
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sub_nonneg.mp H)

def sourceHardyGenerator (R:SourceReferenceMultiwavelet A m)(P:HardyMatrixData m n)(β:Fin n):
    FreqL2 (d+1):=physicalHardyGenerator (plusReferenceFromSource R) P β

lemma actualSpatialAffine_zero (A:Aut (d+1))(f:FreqL2 (d+1)):
    actualSpatialAffine A 0 0 f=f:=by
  apply Lp.ext
  filter_upwards [actualSpatialAffine_ae A 0 0 f] with x hx
  have hOne:(1:Aut (d+1)) x=x:=rfl
  simpa [zpow_zero,detAbs_one,latticeVec_zero,hOne] using hx

/-- The literal generator series on physical space in the source
normalization, with actual zero-translate terms D^j ψ_α. -/
theorem actual_source_hardy_generator_series (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)
    (P:HardyMatrixData m n)(β:Fin n):
    HasSum (fun v:ℕ×Fin m=>P.coeff v.1 (channelBasis n β) v.2 •
      actualSpatialAffine A (v.1:ℤ) 0 (R.psi v.2)) (sourceHardyGenerator R P β):=by
  have H:=physicalHardyGenerator_affine_expansion (plusReferenceFromSource R) P M hA 0 0 β
  rw [actualSpatialAffine_zero] at H
  apply H.congr_fun
  intro v
  rw [(plusReferenceFromSource R).atom]
  simp only [zero_add,iterate_zero_fix (integerFreq M) (integerFreq_zero M)]
  rfl

def SourceHardyParseval (R:SourceReferenceMultiwavelet A m)(P:HardyMatrixData m n):Prop:=
  ∃S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1),
    (∀u:MultiIndex (d+1) n,S (lp.single 2 u 1)=
      actualSpatialAffine A u.1.1 (-u.1.2) (sourceHardyGenerator R P u.2)) ∧ 
    ∀y:FreqL2 (d+1),‖S.adjoint y‖=‖y‖

/-- Physical equality of frame analysis bounds under the actual
translation sign reindexing (no new synthesis object assumption). -/
theorem sourceHardyParseval_iff (R:SourceReferenceMultiwavelet A m)(P:HardyMatrixData m n):
    SourceHardyParseval R P ↔ ActualHardyParseval (plusReferenceFromSource R) P:=by
  classical
  let E:=lpReindex (E:=ℂ) (multiNegateIndex (d+1) n)
  constructor <;> rintro ⟨S,hS,hIso⟩
  · refine ⟨S.comp E.toLinearIsometry.toContinuousLinearMap,?_ ,?_⟩
    · intro u
      change S (E (lp.single 2 u 1))=_
      rw [lpReindex_single,hS]
      rcases u with ⟨⟨i,k⟩,β⟩
      simp [E,multiNegateIndex,sourceHardyGenerator]
    · intro y
      rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,adjoint_equiv_norm,hIso]
  · refine ⟨S.comp E.toLinearIsometry.toContinuousLinearMap,?_ ,?_⟩
    · intro u
      change S (E (lp.single 2 u 1))=_
      rw [lpReindex_single,hS]
      rfl
    · intro y
      rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,adjoint_equiv_norm,hIso]

/-- Literal original Prop. 6.3 Parseval part, including the exact
minimum number of columns and the original minus-translation
physical frame convention. This does not assert the separate ordinary
frame-completion rank problem or rectangular Corona theorem. -/
theorem actual_source_parseval_completion_exact (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m n):
    ((∃s:ℕ,∃Q:HardyMatrixData m s,SourceHardyParseval R (appendHardyData P Q))↔
      HardyConstant P ∧ (1-(P.coeff 0).comp (P.coeff 0).adjoint).IsPositive) ∧ 
    (HardyConstant P→(1-(P.coeff 0).comp (P.coeff 0).adjoint).IsPositive→
      ∃Q:HardyMatrixData m (Module.finrank ℂ (1-(P.coeff 0).comp (P.coeff 0).adjoint).range),
        SourceHardyParseval R (appendHardyData P Q)) ∧ 
    (∀s:ℕ,∀Q:HardyMatrixData m s,SourceHardyParseval R (appendHardyData P Q)→
      Module.finrank ℂ (1-(P.coeff 0).comp (P.coeff 0).adjoint).range ≤ s):=by
  simpa only [sourceHardyParseval_iff,←actual_row_contraction_iff_positive] using
    actual_parseval_completion_exact (plusReferenceFromSource R) M hA hexp P
end
end R157
