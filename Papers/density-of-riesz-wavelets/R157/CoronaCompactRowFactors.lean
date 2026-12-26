import R157.HardyAnalyticMatrix
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.Matrix.Adjugate
namespace R157
open Set Filter Function Matrix
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {m n:ℕ}

def coronaMatrixOfOperator (A:VChannel n→L[ℂ]VChannel m):Matrix (Fin m) (Fin n) ℂ:=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℂ).toBasis A.toLinearMap

lemma coronaMatrixOfOperator_apply (A:VChannel n→L[ℂ]VChannel m)(i:Fin m)(j:Fin n):
    coronaMatrixOfOperator A i j=A (channelBasis n j) i:=by
  simp [coronaMatrixOfOperator,LinearMap.toMatrix_apply,channelBasis]
lemma coronaMatrixOfOperator_continuous:
    Continuous (coronaMatrixOfOperator (m:=m) (n:=n)):=by
  apply continuous_matrix
  intro i j
  simp_rw [coronaMatrixOfOperator_apply]
  exact (PiLp.proj 2 (𝕜:=ℂ) (fun _ : Fin m=>ℂ) i).continuous.comp
    (ContinuousLinearMap.apply ℂ (VChannel m) (channelBasis n j)).continuous
lemma coronaMatrixOfOperator_comp {k:ℕ}(A:VChannel n→L[ℂ]VChannel m)(B:VChannel k→L[ℂ]VChannel n):
    coronaMatrixOfOperator (A.comp B)=coronaMatrixOfOperator A*coronaMatrixOfOperator B:=by
  unfold coronaMatrixOfOperator
  exact LinearMap.toMatrix_comp _ _ _ _ _
lemma coronaMatrixOfOperator_one:
    coronaMatrixOfOperator (1:VChannel m→L[ℂ]VChannel m)=1:=by
  unfold coronaMatrixOfOperator
  exact LinearMap.toMatrix_id (EuclideanSpace.basisFun (Fin m) ℂ).toBasis
lemma coronaMatrixOfOperator_analytic {K:Set ℂ}{P:ℂ→VChannel n→L[ℂ]VChannel m}
    (hP:AnalyticOnNhd ℂ P K)(i:Fin m)(j:Fin n):
    AnalyticOnNhd ℂ (fun z=>coronaMatrixOfOperator (P z) i j) K:=by
  simp_rw [coronaMatrixOfOperator_apply]
  exact ((PiLp.proj 2 (𝕜:=ℂ) (fun _ : Fin m=>ℂ) i).analyticOnNhd _).comp
    ((ContinuousLinearMap.apply ℂ (VChannel m) (channelBasis n j)).analyticOnNhd _ |>.comp hP
      (fun _ _=>Set.mem_univ _)) (fun _ _=>Set.mem_univ _)

/-- Actual finite-dimensional right inverse from a uniform adjoint
lower bound. Here no operator Corona theorem is used. -/
theorem corona_finite_operator_right_inverse (A:VChannel n→L[ℂ]VChannel m)
    {c:ℝ}(hc:0<c)(hL:∀v:VChannel m,c*‖v‖≤‖A.adjoint v‖):
    ∃B:VChannel m→L[ℂ]VChannel n,A.comp B=1:=by
  have hInj:Function.Injective A.adjoint:=by
    intro v w he
    have H:=hL (v-w)
    rw [map_sub,he,sub_self,norm_zero] at H
    have hZ:‖v-w‖=0:=le_antisymm (by
      by_contra! h
      exact (not_lt_of_ge H) (mul_pos hc h)) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hZ)
  let T:=A.comp A.adjoint
  have hT:Function.Injective T:=(ContinuousLinearMap.self_comp_adjoint_injective_iff A).2 hInj
  have hSurj:Function.Surjective T:=(LinearMap.injective_iff_surjective (f:=T.toLinearMap)).mp hT
  have hUnit:IsUnit T:=ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hT,hSurj⟩
  let Q:=Ring.inverse T
  refine ⟨A.adjoint.comp Q,?_⟩
  change T*Q=1
  exact Ring.mul_inverse_cancel T hUnit

/-- A compact family of genuine finite row-surjective matrices admits
finitely many *constant* right-inverse tests, uniformly across the
whole family. Their determinant scalars and adjugate columns have a
common positive lower gap and bounded entries. This avoids assuming
Cauchy--Binet or any analytic Corona input; compactness is only in the
finite-dimensional matrix value space. -/
theorem corona_compact_matrix_factors
    (K:Set (Matrix (Fin m) (Fin n) ℂ))(hK:IsCompact K)
    (hRow:∀P∈K,∃B:Matrix (Fin n) (Fin m) ℂ,P*B=1):
    ∃l:ℕ,∃Q:Fin l→Matrix (Fin n) (Fin m) ℂ,∃δ C:ℝ,0<δ∧0<C∧
      (∀P∈K,δ≤∑i:Fin l,‖(P*Q i).det‖^2)∧
      (∀i P,P∈K→‖(P*Q i).det‖≤C)∧
      (∀i P,P∈K→∀j k,‖(Q i*Matrix.adjugate (P*Q i)) j k‖≤C):=by
  classical
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let B:K→Matrix (Fin n) (Fin m) ℂ:=fun P=>Classical.choose (hRow P P.property)
  have hB:∀P:K,(P:Matrix (Fin m) (Fin n) ℂ)*B P=1:=fun P=>Classical.choose_spec (hRow P P.property)
  let V:K→Set K:=fun P=>{T:K|((T:Matrix (Fin m) (Fin n) ℂ)*B P).det≠0}
  have hV:∀P,IsOpen (V P):=by
    intro P
    exact isOpen_ne_fun ((continuous_subtype_val.matrix_mul continuous_const).matrix_det) continuous_const
  have hCover:(Set.univ:Set K)⊆⋃P:K,V P:=by
    intro P hP
    apply mem_iUnion.mpr
    refine ⟨P,?_⟩
    change ((P:Matrix (Fin m) (Fin n) ℂ)*B P).det≠0
    rw [hB P,Matrix.det_one];norm_num
  obtain ⟨s,hs⟩:=isCompact_univ.elim_finite_subcover V hV hCover
  let l:=Fintype.card (↑s)
  let e:Fin l≃↑s:=(Fintype.equivFin (↑s)).symm
  let Q:Fin l→Matrix (Fin n) (Fin m) ℂ:=fun j=>B (e j).1
  have hNZ:∀P∈K,∃j:Fin l,(P*Q j).det≠0:=by
    intro P hP
    have H:=hs (show (⟨P,hP⟩:K)∈Set.univ from trivial)
    obtain ⟨i,hi⟩:=mem_iUnion.mp H
    obtain ⟨his,hVi⟩:=mem_iUnion.mp hi
    let j:=e.symm ⟨i,his⟩
    refine ⟨j,?_⟩
    change (P*B (e j).1).det≠0
    rw [show e j=⟨i,his⟩ from e.apply_symm_apply _]
    exact hVi
  let F:=fun P:Matrix (Fin m) (Fin n) ℂ=>∑j:Fin l,‖(P*Q j).det‖^2
  have hFC:Continuous F:=continuous_finsetSum _ (fun j _=>(continuous_id.matrix_mul continuous_const).matrix_det.norm.pow 2)
  have hPos:∀P∈K,0<F P:=by
    intro P hP
    obtain ⟨j,hj⟩:=hNZ P hP
    have H:‖(P*Q j).det‖^2≤F P:=by
      unfold F
      exact Finset.single_le_sum (s:=Finset.univ) (f:=fun i:Fin l=>‖(P*Q i).det‖^2)
        (fun _ _=>sq_nonneg _) (Finset.mem_univ j)
    exact (sq_pos_of_pos (norm_pos_iff.mpr hj)).trans_le H
  obtain ⟨δ,hδ,hLow⟩:=hK.exists_forall_le' hFC.continuousOn hPos
  let G:=fun P:Matrix (Fin m) (Fin n) ℂ=>1+
     ∑i:Fin l,(‖(P*Q i).det‖+∑j:Fin n,∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖)
  have hGC:Continuous G:=by
    unfold G
    apply continuous_const.add
    refine continuous_finsetSum (s:=Finset.univ) (f:=fun i:Fin l=>fun P:Matrix (Fin m) (Fin n) ℂ=>‖(P*Q i).det‖+∑j:Fin n,∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖) ?_
    intro i hi
    have hProd:Continuous (fun P:Matrix (Fin m) (Fin n) ℂ=>P*Q i):=continuous_id.matrix_mul continuous_const
    apply hProd.matrix_det.norm.add
    refine continuous_finsetSum (s:=Finset.univ) (f:=fun j:Fin n=>fun P:Matrix (Fin m) (Fin n) ℂ=>∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖) ?_
    intro j hj
    refine continuous_finsetSum (s:=Finset.univ) (f:=fun k:Fin m=>fun P:Matrix (Fin m) (Fin n) ℂ=>‖(Q i*Matrix.adjugate (P*Q i)) j k‖) ?_
    intro k hk
    exact ((continuous_const.matrix_mul hProd.matrix_adjugate).matrix_elem j k).norm
  obtain ⟨C0,hC0⟩:=hK.exists_bound_of_continuousOn hGC.continuousOn
  let C:=max 1 C0
  have hC:0<C:=zero_lt_one.trans_le (le_max_left _ _)
  have hG:∀P∈K,G P≤C:=by
    intro P hP
    have H:=hC0 P hP
    exact (le_abs_self _).trans (H.trans (le_max_right _ _))
  refine ⟨l,Q,δ,C,hδ,hC,hLow,?_ ,?_⟩
  · intro i P hP
    have hCore:‖(P*Q i).det‖≤‖(P*Q i).det‖+
        ∑j:Fin n,∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖:=le_add_of_nonneg_right (by positivity)
    have H:=Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i:Fin l=>‖(P*Q i).det‖+∑j:Fin n,∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖)
      (fun j _=>add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _)))) (Finset.mem_univ i)
    exact hCore.trans (H.trans ((le_add_of_nonneg_left zero_le_one).trans (hG P hP)))
  · intro i P hP j k
    have H1:‖(Q i*Matrix.adjugate (P*Q i)) j k‖≤
      ∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖:=
      Finset.single_le_sum (s:=Finset.univ) (f:=fun k:Fin m=>‖(Q i*Matrix.adjugate (P*Q i)) j k‖)
        (fun _ _=>norm_nonneg _) (Finset.mem_univ k)
    have H2:(∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖)≤
      ∑j:Fin n,∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖:=
      Finset.single_le_sum (s:=Finset.univ) (f:=fun j:Fin n=>∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖)
        (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (Finset.mem_univ j)
    have H3: (∑j:Fin n,∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖)≤
        ‖(P*Q i).det‖+∑j:Fin n,∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖:=
      le_add_of_nonneg_left (norm_nonneg _)
    have H4:=Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i:Fin l=>‖(P*Q i).det‖+∑j:Fin n,∑k:Fin m,‖(Q i*Matrix.adjugate (P*Q i)) j k‖)
      (fun j _=>add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _)))) (Finset.mem_univ i)
    exact H1.trans (H2.trans (H3.trans (H4.trans ((le_add_of_nonneg_left zero_le_one).trans (hG P hP)))))
end
end R157
