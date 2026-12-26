import R369.ActualSphereHull
namespace R369.Actual
open Set Filter Finset Metric Matrix
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace Matrix ComplexOrder
noncomputable section
set_option maxHeartbeats 2800000
variable {𝕜:Type*} [RCLike 𝕜] {ι:Type*} [Fintype ι]

lemma sphere_tuple_representation {d:ℕ} (f:ι→Euc 𝕜 d) {u:ι→ℝ} (hu:u∈exactSphereHull f):
    ∃ X:Fin d→Euc 𝕜 d,tupleEnergy X=1 ∧ tupleMoment f X=u:=by
  obtain ⟨J,hJ,w,z,hw,hw1,hz,hEq⟩:=mem_convexHull_iff_exists_fintype.mp hu
  choose y hy hyEq using hz
  let X:=fun j:J=>(Real.sqrt (w j):𝕜) • y j
  have hX:∑ j,‖X j‖^2=1:=by
    rw [←hw1]
    apply sum_congr rfl;intro j _
    have hY:‖y j‖=1:=by rw [←dist_zero_right];exact mem_sphere.mp (hy j)
    simp [X,norm_smul,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),hY,Real.sq_sqrt (hw j)]
  have hE (i:ι):u i=∑ j:J,‖inner 𝕜 (X j) (f i)‖^2:=by
    have H:=congrFun hEq i
    rw [←H]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←hyEq,momentVector,X,inner_smul_left,norm_mul,RCLike.norm_conj,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw _)]
    apply sum_congr rfl;intro j _
    rw [norm_inner_symm (f i) (y j)]
  obtain ⟨Y,hY,hD⟩:=covariance_fixed_tuple X
  exact ⟨Y,hY.trans hX,funext fun i=>(hD (f i)).trans (hE i).symm⟩

theorem sphereHull_exact_tuple {d:ℕ} (hd:0<d) (f:ι→Euc 𝕜 d):
    exactSphereHull f=tupleMoment f '' {X:Fin d→Euc 𝕜 d|tupleEnergy X=1}:=by
  ext u
  constructor
  · intro h;obtain ⟨X,hX,hEq⟩:=sphere_tuple_representation f h
    exact ⟨X,hX,hEq⟩
  · rintro ⟨X,hX,rfl⟩;exact tuple_energy_one_mem hd f X hX

theorem exactSphereHull_compact {d:ℕ} (hd:0<d) (f:ι→Euc 𝕜 d):IsCompact (exactSphereHull f):=by
  rw [sphereHull_exact_tuple hd f]
  apply IsCompact.image _ (tupleMoment_continuous f)
  have hC:Continuous (tupleEnergy (𝕜:=𝕜) (d:=d)):=continuous_finset_sum _ (fun j _=>(continuous_apply j).norm.pow 2)
  exact (fixed_tuple_compact d).of_isClosed_subset (isClosed_singleton.preimage hC) (fun X hX=>le_of_eq hX)

def densityMoment {d:ℕ} (f:ι→Euc 𝕜 d) (D:Matrix (Fin d) (Fin d) 𝕜):ι→ℝ:=
  fun i=>RCLike.re (inner 𝕜 (f i) (D.toEuclideanLin (f i)))

lemma covariance_trace {d:ℕ} {J:Type*} [Fintype J] (X:J→Euc 𝕜 d):
    RCLike.re (Matrix.trace (columnMatrix X*(columnMatrix X).conjTranspose))=∑ j,‖X j‖^2:=by
  classical
  unfold Matrix.trace
  rw [map_sum]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum,columnMatrix]
  simp_rw [show ∀ j:Fin d,∀ k:J,RCLike.re (X k j*star (X k j))=‖X k j‖^2 from fun j k=>by
    change RCLike.re (X k j*(starRingEnd 𝕜) (X k j))=_
    rw [RCLike.mul_conj,←RCLike.ofReal_pow,RCLike.ofReal_re]]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]

lemma covariance_moment {d:ℕ} (f:ι→Euc 𝕜 d) (X:Fin d→Euc 𝕜 d):
    densityMoment f (columnMatrix X*(columnMatrix X).conjTranspose)=tupleMoment f X:=by
  funext i
  unfold densityMoment tupleMoment
  rw [matrix_action_mul,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,←LinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K,←RCLike.ofReal_pow,RCLike.ofReal_re,EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
  simp_rw [columnMatrix_adj_apply]

theorem exactDensityHull {d:ℕ} (hd:0<d) (f:ι→Euc 𝕜 d):
    exactSphereHull f={u|∃ D:Matrix (Fin d) (Fin d) 𝕜,D.PosSemidef ∧ RCLike.re D.trace=1 ∧ densityMoment f D=u}:=by
  rw [sphereHull_exact_tuple hd f]
  ext u
  constructor
  · rintro ⟨X,hX,rfl⟩
    exact ⟨columnMatrix X*(columnMatrix X).conjTranspose,posSemidef_self_mul_conjTranspose _,(covariance_trace X).trans hX,covariance_moment f X⟩
  · rintro ⟨D,hD,hTr,rfl⟩
    let S:=hD.sqrt
    let X:=fun j:Fin d=>(WithLp.equiv 2 (Fin d→𝕜)).symm (fun k=>S k j)
    have hA:columnMatrix X=S:=rfl
    have hEq:columnMatrix X*(columnMatrix X).conjTranspose=D:=by
      rw [hA,hD.posSemidef_sqrt.1.eq,hD.sqrt_mul_self]
    refine ⟨X,?_,?_⟩
    · have H:=covariance_trace X
      rw [hEq,hTr] at H
      exact H.symm
    · have H:=covariance_moment f X
      rwa [hEq,eq_comm] at H

end
end R369.Actual
