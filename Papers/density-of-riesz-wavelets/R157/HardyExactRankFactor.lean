import R157.PhysicalMultiMask
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
namespace R157
open Set Filter Finset Function
open scoped Topology ENNReal InnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {k m n:ℕ}
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℂ E][FiniteDimensional ℂ E][CompleteSpace E]

/-- Literal finite column synthesis into an actual finite-dimensional
Hilbert space. -/
def finiteRankColumns (u:Fin k→E):VChannel k→L[ℂ]E:=
  ∑i:Fin k,(innerSL ℂ (channelBasis k i)).smulRight (u i)
lemma finiteRankColumns_apply (u:Fin k→E)(v:VChannel k):
    finiteRankColumns u v=∑i:Fin k,v i•u i:=by
  rw [finiteRankColumns,ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,channelBasis_inner]
lemma finiteRankColumns_basis (u:Fin k→E)(j:Fin k):
    finiteRankColumns u (channelBasis k j)=u j:=by
  classical
  rw [finiteRankColumns_apply]
  simp only [channelBasis_coords]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl,one_smul]
  · intro i hi hij; rw [if_neg hij,zero_smul]
  · simp
lemma finiteRankColumns_adjoint_coord (u:Fin k→E)(y:E)(j:Fin k):
    (finiteRankColumns u).adjoint y j=inner ℂ (u j) y:=by
  rw [←channelBasis_inner,ContinuousLinearMap.adjoint_inner_right,finiteRankColumns_basis]
lemma finiteRankColumns_gram (u:Fin k→E):
    (finiteRankColumns u).comp (finiteRankColumns u).adjoint=∑i:Fin k,InnerProductSpace.rankOne ℂ (u i) (u i):=by
  apply ContinuousLinearMap.ext
  intro y
  rw [ContinuousLinearMap.comp_apply,finiteRankColumns_apply,ContinuousLinearMap.sum_apply]
  simp only [finiteRankColumns_adjoint_coord,InnerProductSpace.rankOne_apply]

/-- Exact-rank factorization of a positive Hilbert-space operator.
First use the actual finite-dimensional spectral rank-one factor,
then restrict the coefficient space to the genuine range of its
adjoint. This removes every redundant column, with no rank assumption. -/
theorem actual_positive_exact_rank_factor (D:E→L[ℂ]E)(hD:D.IsPositive):
    ∃Q:VChannel (Module.finrank ℂ D.range)→L[ℂ]E,Q.comp Q.adjoint=D:=by
  obtain ⟨k,u,hU⟩:=ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.1 hD
  let B:=finiteRankColumns u
  have hB:B.comp B.adjoint=D:=(finiteRankColumns_gram u).trans hU.symm
  let W:=B.adjoint.range
  have hRange:D.range=B.range:=by
    have H:=B.toLinearMap.range_self_comp_adjoint
    rw [ContinuousLinearMap.adjoint_toLinearMap] at H
    change (B.comp B.adjoint).range=B.range at H
    rwa [hB] at H
  have hDim:Module.finrank ℂ W=Module.finrank ℂ D.range:=by
    have H:=B.toLinearMap.finrank_range_adjoint
    rw [ContinuousLinearMap.adjoint_toLinearMap] at H
    change Module.finrank ℂ W=Module.finrank ℂ B.range at H
    rw [hRange]
    exact H
  let J:VChannel (Module.finrank ℂ D.range)≃ₗᵢ[ℂ]W:=by
    rw [←hDim]
    exact (stdOrthonormalBasis ℂ W).repr.symm
  let I:=W.subtypeₗᵢ.comp J.toLinearIsometry
  let L:=I.toContinuousLinearMap
  have hL:L.adjoint.comp L=1:=I.adjoint_comp_self
  let Q:=B.comp L
  refine ⟨Q,?_⟩
  have hOn:∀y:E,L (L.adjoint (B.adjoint y))=B.adjoint y:=by
    intro y
    let x:=J.symm ⟨B.adjoint y,⟨y,rfl⟩⟩
    have H:L x=B.adjoint y:=by
      change (J x:VChannel k)=_
      unfold x
      rw [LinearIsometryEquiv.apply_symm_apply]
    have hX:L.adjoint (L x)=x:=DFunLike.congr_fun hL x
    rw [←H,hX,H]
  apply ContinuousLinearMap.ext
  intro y
  change B (L ((B.comp L).adjoint y))=D y
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,hOn]
  exact DFunLike.congr_fun hB y

/-- No smaller coefficient space can factor the same actual positive
operator. The rank is its range finrank, exactly as in the paper. -/
theorem actual_positive_rank_minimal (D:E→L[ℂ]E)(Q:VChannel k→L[ℂ]E)
    (h:Q.comp Q.adjoint=D):Module.finrank ℂ D.range≤k:=by
  have H:=Q.toLinearMap.range_self_comp_adjoint
  rw [ContinuousLinearMap.adjoint_toLinearMap] at H
  change (Q.comp Q.adjoint).range=Q.range at H
  rw [h] at H
  rw [H]
  simpa only [finrank_euclideanSpace_fin] using Q.toLinearMap.finrank_range_le

lemma actual_row_defect_positive (P:VChannel n→L[ℂ]VChannel m)
    (hP:∀v:VChannel m,‖P.adjoint v‖≤‖v‖):
    (1-P.comp P.adjoint).IsPositive:=by
  apply ContinuousLinearMap.isPositive_def'.2
  constructor
  · change star (1-P.comp P.adjoint)=1-P.comp P.adjoint
    rw [star_sub,star_one,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  · intro v
    change 0≤(inner ℂ ((1-P.comp P.adjoint) v) v).re
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.comp_apply,
      inner_sub_left,←ContinuousLinearMap.adjoint_inner_right P (P.adjoint v) v,Complex.sub_re]
    change 0≤RCLike.re (inner ℂ v v)-RCLike.re (inner ℂ (P.adjoint v) (P.adjoint v))
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hP v) 2)

/-- Exact finite matrix completion rank for a constant Hardy symbol:
one obtains a coisometric row by appending precisely rank(I-PP*)
columns, and fewer cannot work. -/
theorem actual_constant_parseval_completion (P:VChannel n→L[ℂ]VChannel m)
    (hP:∀v:VChannel m,‖P.adjoint v‖≤‖v‖):
    (∃Q:VChannel (Module.finrank ℂ (1-P.comp P.adjoint).range)→L[ℂ]VChannel m,
      P.comp P.adjoint+Q.comp Q.adjoint=1)∧
    (∀s:ℕ,∀Q:VChannel s→L[ℂ]VChannel m,P.comp P.adjoint+Q.comp Q.adjoint=1→
      Module.finrank ℂ (1-P.comp P.adjoint).range≤s):=by
  let D:VChannel m→L[ℂ]VChannel m:=1-P.comp P.adjoint
  obtain ⟨Q,hQ⟩:=actual_positive_exact_rank_factor D (actual_row_defect_positive P hP)
  constructor
  · refine ⟨Q,?_⟩
    rw [hQ]
    unfold D
    abel
  · intro s Q h
    have hD:Q.comp Q.adjoint=D:=by
      unfold D
      rw [eq_sub_iff_add_eq]
      simpa only [add_comm] using h
    exact actual_positive_rank_minimal D Q hD
end
end R157
