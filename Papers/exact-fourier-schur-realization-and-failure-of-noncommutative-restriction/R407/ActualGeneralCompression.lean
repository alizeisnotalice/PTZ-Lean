import R407.ActualOperatorDilation
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I:Type*} [Fintype I]
local instance : DecidableEq (I⊕I) := Classical.decEq _

def pairedVectors (v:I→H):I⊕I→HilbertPair H :=
  Sum.elim (fun i=>(WithLp.equiv 2 (H×H)).symm (v i,0))
    (fun i=>(WithLp.equiv 2 (H×H)).symm (0,v i))

lemma pairedVectors_orthonormal (v:I→H)(hv:Orthonormal ℂ v):
    Orthonormal ℂ (pairedVectors v) := by
  rw [orthonormal_iff_ite]
  rintro (i|i) (j|j) <;>
    simp [pairedVectors,orthonormal_iff_ite.mp hv]

lemma matrixCompression_star (v:I→H)(T:HOp H):
    matrixCompression v (star T)=star (matrixCompression v T) := by
  ext i j
  change ⟪v i,star T (v j)⟫_ℂ=star ⟪v j,T (v i)⟫_ℂ
  rw [show ⟪v i,star T (v j)⟫_ℂ=⟪T (v i),v j⟫_ℂ from ContinuousLinearMap.adjoint_inner_right _ _ _]
  exact (inner_conj_symm _ _).symm

lemma compression_operatorDilation (v:I→H)(T:HOp H):
    matrixCompression (pairedVectors v) (operatorDilation T)=hermitianDilation (matrixCompression v T) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [pairedVectors,matrixCompression,hermitianDilation,Matrix.fromBlocks,←matrixCompression_star]

lemma hermitianPNorm_pow_trace (A:Matrix I I ℂ)(hA:A.IsHermitian) {p:ℝ}(hp:0<p):
    (hermitianPNorm p A hA)^p=
      Complex.re (Matrix.trace (cfc (fun t:ℝ=>|t|^p) A)) := by
  rw [matrix_trace_cfc A hA]
  simp only [Complex.re_sum,Complex.ofReal_re]
  unfold hermitianPNorm finiteRealPNorm
  rw [←Real.rpow_mul (Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)),
    show (1/p)*p=1 by field_simp,Real.rpow_one]

lemma hermitianDilation_trace_moment (A:Matrix I I ℂ){p:ℝ}(hp:0<p):
    Complex.re (Matrix.trace (cfc (fun t:ℝ=>|t|^p) (hermitianDilation A)))=
      2*(finiteSchatten p A)^p := by
  rw [←hermitianPNorm_pow_trace _ (hermitianDilation_self A) hp,hermitianDilation_norm A hp,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (finiteSchatten_nonneg p A),
    ←Real.rpow_mul (by norm_num:0≤(2:ℝ)),show (1/p)*p=1 by field_simp,Real.rpow_one]

/-- General actual operator finite compression estimate, no selfadjoint
assumption and no missing p<2 argument. Doubling transports the already
proved actual scalar vector Jensen inequality. -/
theorem actual_general_compression_budget (v:I→H)(hv:Orthonormal ℂ v)
    (T:HOp H){p:ℝ}(hp:1≤p):
    2*(finiteSchatten p (matrixCompression v T))^p≤
      (∑i:I,Complex.re ⟪v i,cfc (fun t:ℝ=>t^(p/2)) (T*star T) (v i)⟫_ℂ)+
      (∑i:I,Complex.re ⟪v i,cfc (fun t:ℝ=>t^(p/2)) (star T*T) (v i)⟫_ℂ) := by
  let w:=pairedVectors v
  let W:=operatorDilation T
  let hW:=operatorDilation_self T
  let C:=matrixCompression w W
  let hC:=matrixCompression_hermitian w W hW
  have hh:=actual_hermitian_compression_budget w (pairedVectors_orthonormal v hv) W hW hp
  change (∑i:I⊕I,|hC.eigenvalues i|^p)≤_ at hh
  have he:Complex.re (Matrix.trace (cfc (fun t:ℝ=>|t|^p) C))=
      ∑i:I⊕I,|hC.eigenvalues i|^p:=by
    rw [matrix_trace_cfc C hC];simp only [Complex.re_sum,Complex.ofReal_re]
  rw [←he] at hh
  have hM:C=hermitianDilation (matrixCompression v T):=compression_operatorDilation v T
  rw [hM,hermitianDilation_trace_moment _ (zero_lt_one.trans_le hp)] at hh
  change _≤∑i:I⊕I,Complex.re ⟪w i,cfc (fun t:ℝ=>|t|^p) (operatorDilation T) (w i)⟫_ℂ at hh
  rw [operatorDilation_abs_power T (zero_lt_one.trans_le hp),Fintype.sum_sum_type] at hh
  simpa [w,pairedVectors,WithLp.prod_inner_apply] using hh
end
end R407
