import R369.ActualDual
namespace R369.Actual
open Set Filter Finset Metric Matrix
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace Matrix ComplexOrder
noncomputable section
set_option maxHeartbeats 2300000

abbrev Euc (𝕜:Type*) (d:ℕ) [RCLike 𝕜]:=EuclideanSpace 𝕜 (Fin d)
variable {𝕜:Type*} [RCLike 𝕜]

def columnMatrix {d:ℕ} {ι:Type*} [Fintype ι] (X:ι→Euc 𝕜 d):Matrix (Fin d) ι 𝕜:=fun j i=>X i j

theorem matrix_action_mul {ι κ τ:Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
    (A:Matrix ι κ 𝕜) (B:Matrix κ τ 𝕜) (x:EuclideanSpace 𝕜 τ):
    (A*B).toEuclideanLin x=A.toEuclideanLin (B.toEuclideanLin x):=by
  rw [Matrix.toEuclideanLin_apply,Matrix.toEuclideanLin_apply]
  congr 1
  rw [Matrix.piLp_equiv_toEuclideanLin_apply,Matrix.mulVec_mulVec]

lemma columnMatrix_adj_apply {d:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι] (X:ι→Euc 𝕜 d) (x:Euc 𝕜 d) (i:ι):
    (LinearMap.adjoint (columnMatrix X).toEuclideanLin x) i=inner 𝕜 (X i) x:=by
  rw [←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,Matrix.toEuclideanLin_apply,PiLp.inner_apply]
  change ∑ j:Fin d,star (X i j)*x j=∑ j:Fin d,inner 𝕜 (X i j) (x j)
  apply sum_congr rfl
  intro j _
  rw [RCLike.inner_apply,starRingEnd_apply]
  ring

/-- Actual covariance square root: arbitrary finite column families, all
real and complex dimensions, via genuine positive semidefinite matrix and
Mathlib's verified square root. -/
theorem covariance_square_root {d:ℕ} {ι:Type*} [Fintype ι] (X:ι→Euc 𝕜 d):
    ∃ L:Euc 𝕜 d→ₗ[𝕜]Euc 𝕜 d,LinearMap.adjoint L=L ∧
      ∀ x:Euc 𝕜 d,‖L x‖^2=∑ i,‖inner 𝕜 (X i) x‖^2:=by
  classical
  let A:=columnMatrix X
  let D:=A*A.conjTranspose
  have hD:D.PosSemidef:=Matrix.posSemidef_self_mul_conjTranspose A
  let S:=hD.sqrt
  let L:=S.toEuclideanLin
  have hS:S.PosSemidef:=hD.posSemidef_sqrt
  have hSq:S*S=D:=hD.sqrt_mul_self
  have hAdj:LinearMap.adjoint L=L:=by
    unfold L
    rw [←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hS.1.eq]
  refine ⟨L,hAdj,?_⟩
  intro x
  have hAX:LinearMap.adjoint L (L x)=A.toEuclideanLin (LinearMap.adjoint A.toEuclideanLin x):=by
    rw [hAdj]
    unfold L
    rw [←matrix_action_mul,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,←matrix_action_mul,hSq]
  have hInner:inner 𝕜 (L x) (L x)=inner 𝕜 (LinearMap.adjoint A.toEuclideanLin x) (LinearMap.adjoint A.toEuclideanLin x):=by
    rw [←LinearMap.adjoint_inner_right L, hAX,←LinearMap.adjoint_inner_left A.toEuclideanLin]
  have hN:‖L x‖^2=‖LinearMap.adjoint A.toEuclideanLin x‖^2:=by
    have H:=congrArg RCLike.re hInner
    simpa only [inner_self_eq_norm_sq_to_K,←RCLike.ofReal_pow,RCLike.ofReal_re] using H
  rw [hN,EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
  simp_rw [show ∀ i:ι,(LinearMap.adjoint A.toEuclideanLin x) i=inner 𝕜 (X i) x from fun i=>columnMatrix_adj_apply X x i]

end
end R369.Actual
