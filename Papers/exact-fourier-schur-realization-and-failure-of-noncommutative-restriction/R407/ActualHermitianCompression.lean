import R407.ActualOperatorJensen
import R407.ActualSchattenNorm
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I:Type*} [Fintype I]

/-- Genuine matrix compression to the specified vectors. -/
def matrixCompression (v:I→H) (T:HOp H) : Matrix I I ℂ :=
  fun i j=>⟪v i,T (v j)⟫_ℂ

lemma matrixCompression_hermitian (v:I→H) (T:HOp H) (hT:IsSelfAdjoint T) :
    (matrixCompression v T).IsHermitian := by
  ext i j
  change star ⟪v j,T (v i)⟫_ℂ=⟪v i,T (v j)⟫_ℂ
  change (starRingEnd ℂ) ⟪v j,T (v i)⟫_ℂ= _
  rw [inner_conj_symm]
  have he:=ContinuousLinearMap.adjoint_inner_left T (v j) (v i)
  change ⟪star T (v i),v j⟫_ℂ=⟪v i,T (v j)⟫_ℂ at he
  rw [hT.star_eq] at he
  exact he

def mixVectors (v:I→H) (U:Matrix I I ℂ) (j:I) : H :=
  ∑i:I,U i j • v i

lemma matrixCompression_mix (v:I→H) (T:HOp H) (U:Matrix I I ℂ) :
    matrixCompression (mixVectors v U) T=star U*matrixCompression v T*U := by
  ext i j
  unfold matrixCompression mixVectors
  rw [map_sum,sum_inner,Matrix.mul_apply]
  simp_rw [inner_smul_left,inner_sum,map_smul,inner_smul_right,Matrix.mul_apply,Matrix.star_apply]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  change (starRingEnd ℂ) (U l i) * (U k j * ⟪v l,T (v k)⟫_ℂ)=(starRingEnd ℂ) (U l i) * ⟪v l,T (v k)⟫_ℂ * U k j
  ring

lemma mixVectors_unit_norm (v:I→H) (hv:Orthonormal ℂ v)
    (U:Matrix I I ℂ) (hU:star U*U=1) (i:I) :
    ‖mixVectors v U i‖=1 := by
  have he:matrixCompression v (1:HOp H)=1:=by
    ext i j
    simp only [matrixCompression,ContinuousLinearMap.one_apply,orthonormal_iff_ite.mp hv,Matrix.one_apply]
  have hh:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M i i))
    (matrixCompression_mix v (1:HOp H) U)
  rw [he,mul_one,hU] at hh
  change Complex.re ⟪mixVectors v U i,((1:HOp H) (mixVectors v U i))⟫_ℂ=Complex.re ((1:Matrix I I ℂ) i i) at hh
  rw [Matrix.one_apply_eq,Complex.one_re,ContinuousLinearMap.one_apply] at hh
  rw [show Complex.re ⟪mixVectors v U i,mixVectors v U i⟫_ℂ=‖mixVectors v U i‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _] at hh
  nlinarith [norm_nonneg (mixVectors v U i)]

lemma matrixCompression_trace_mix (v:I→H) (T:HOp H) (U:Matrix I I ℂ)
    (hU:U*star U=1) :
    Matrix.trace (matrixCompression (mixVectors v U) T)=Matrix.trace (matrixCompression v T) := by
  rw [matrixCompression_mix,Matrix.trace_mul_comm,←mul_assoc,hU,one_mul]

/-- Actual Schatten p moment of ANY finite orthonormal compression of a
bounded selfadjoint Hilbert operator is dominated by the sum of the true
operator |T|^p quadratic forms on that orthonormal family. -/
theorem actual_hermitian_compression_budget (v:I→H) (hv:Orthonormal ℂ v)
    (T:HOp H) (hT:IsSelfAdjoint T) {p:ℝ}(hp:1≤p) :
    (∑i:I,|(matrixCompression_hermitian v T hT).eigenvalues i|^p)≤
      ∑i:I,Complex.re ⟪v i,cfc (fun t:ℝ=>|t|^p) T (v i)⟫_ℂ := by
  let A:=matrixCompression v T
  let hA:=matrixCompression_hermitian v T hT
  let U:Matrix I I ℂ:=hA.eigenvectorUnitary
  have hU:star U*U=1:=unitary.star_mul_self_of_mem (SetLike.coe_mem hA.eigenvectorUnitary)
  have hU':U*star U=1:=unitary.mul_star_self_of_mem (SetLike.coe_mem hA.eigenvectorUnitary)
  have hd:star U*A*U=Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ)) := by
    calc
      star U*A*U = star U*(U*Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ))*star U)*U :=
        congrArg (fun X:Matrix I I ℂ=>star U*X*U) hA.spectral_theorem
      _ = _ := by rw [←mul_assoc (star U),←mul_assoc (star U),hU,one_mul,mul_assoc,hU,mul_one]
  let w:=mixVectors v U
  have hdiag (i:I) : Complex.re ⟪w i,T (w i)⟫_ℂ=hA.eigenvalues i := by
    have he:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M i i)) (matrixCompression_mix v T U)
    change Complex.re ⟪w i,T (w i)⟫_ℂ=Complex.re ((star U*A*U) i i) at he
    simpa only [hd,Matrix.diagonal_apply_eq,Complex.ofReal_re] using he
  let B:=cfc (fun t:ℝ=>|t|^p) T
  calc
    _≤∑i:I,Complex.re ⟪w i,B (w i)⟫_ℂ:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [←hdiag i]
      exact actual_vector_Jensen T hT (w i) (mixVectors_unit_norm v hv U hU i) hp
    _ = _ := by
      have he:=congrArg Complex.re (matrixCompression_trace_mix v B U hU')
      simpa only [Matrix.trace,Matrix.diag,matrixCompression,Complex.re_sum] using he
end
end R407
