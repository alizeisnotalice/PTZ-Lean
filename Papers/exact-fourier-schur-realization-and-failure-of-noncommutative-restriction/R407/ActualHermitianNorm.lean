import R407.ActualBlockTraceP
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
variable {I:Type*} [Fintype I]

/-- Ordinary finite real l^p norm, using actual scalar powers. -/
def finiteRealPNorm (p:ℝ) (x:I→ℝ) : ℝ := (∑i:I,|x i|^p)^(1/p)

lemma finiteRealPNorm_triangle {p:ℝ} (hp:1≤p) (x y:I→ℝ) :
    finiteRealPNorm p (x+y)≤finiteRealPNorm p x+finiteRealPNorm p y := by
  let q:=ENNReal.ofReal p
  have hp0:0<p:=lt_of_lt_of_le zero_lt_one hp
  have hq:q.toReal=p:=ENNReal.toReal_ofReal hp0.le
  letI:Fact (1≤q):=⟨by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hp⟩
  let X:lp (fun _ : I=>ℝ) q:=⟨x,memℓp_gen ((hasSum_fintype _).summable)⟩
  let Y:lp (fun _ : I=>ℝ) q:=⟨y,memℓp_gen ((hasSum_fintype _).summable)⟩
  have h : ‖X+Y‖≤‖X‖+‖Y‖:=norm_add_le _ _
  simp only [lp.norm_eq_tsum_rpow (by rw [hq];exact hp0),hq,tsum_fintype,Real.norm_eq_abs] at h
  exact h

/-- Scalar convexity/Jensen for signed data and stochastic weights. -/
lemma weighted_abs_rpow_le {p:ℝ}(hp:1≤p) (w x:I→ℝ)
    (hw:∀i,0≤w i) (ht:∑i:I,w i=1) :
    |∑i:I,w i*x i|^p≤∑i:I,w i*|x i|^p := by
  have hAbs:|∑i:I,w i*x i|≤∑i:I,w i*|x i| := by
    have hh:=Finset.abs_sum_le_sum_abs (fun i:I=>w i*x i) Finset.univ
    simpa only [abs_mul,abs_of_nonneg (hw _)] using hh
  apply (Real.rpow_le_rpow (abs_nonneg _) hAbs (zero_le_one.trans hp)).trans
  exact (convexOn_rpow hp).map_sum_le (fun i _=>hw i) ht (fun i _=>abs_nonneg (x i))

lemma unitary_weight_col (W:Matrix I I ℂ) (hW:star W*W=1) (i:I) :
    ∑j:I,Complex.normSq (W j i)=1 := by
  have hh:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M i i)) hW
  simp only [Matrix.mul_apply,Complex.re_sum,Matrix.one_apply_eq,Complex.one_re,Matrix.star_apply] at hh
  simpa [Complex.mul_re,Complex.normSq,Complex.star_def] using hh

lemma unitary_weight_row (W:Matrix I I ℂ) (hW:W*star W=1) (i:I) :
    ∑j:I,Complex.normSq (W i j)=1 := by
  have hh:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M i i)) hW
  simp only [Matrix.mul_apply,Complex.re_sum,Matrix.one_apply_eq,Complex.one_re,Matrix.star_apply] at hh
  simpa [Complex.mul_re,Complex.normSq,Complex.star_def] using hh

lemma diag_unitary_weight (W:Matrix I I ℂ) (x:I→ℝ) (i:I) :
    Complex.re ((star W*Matrix.diagonal (fun j=>(x j:ℂ))*W) i i)
      =∑j:I,Complex.normSq (W j i)*x j := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.mul_diagonal,Matrix.star_apply]
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq,Complex.star_def]
  ring

/-- Diagonal of any unitary conjugate obeys the spectral p-moment bound,
including negative eigenvalues. -/
theorem hermitian_diag_p_budget (H:Matrix I I ℂ) (hH:H.IsHermitian)
    (U:Matrix I I ℂ) (hU:star U*U=1) (hU':U*star U=1)
    {p:ℝ} (hp:1≤p) :
    (∑i:I,|Complex.re ((star U*H*U) i i)|^p)≤∑j:I,|hH.eigenvalues j|^p := by
  let V:Matrix I I ℂ:=hH.eigenvectorUnitary
  let W:=star V*U
  have hV:star V*V=1:=unitary.star_mul_self_of_mem (SetLike.coe_mem hH.eigenvectorUnitary)
  have hV':V*star V=1:=unitary.mul_star_self_of_mem (SetLike.coe_mem hH.eigenvectorUnitary)
  have hW:star W*W=1:=by unfold W;rw [StarMul.star_mul,star_star,mul_assoc (star U),
    ←mul_assoc V (star V) U,hV',one_mul,hU]
  have hW':W*star W=1:=by unfold W;rw [StarMul.star_mul,star_star,mul_assoc (star V),
    ←mul_assoc U (star U) V,hU',one_mul,hV]
  have hDiag:star U*H*U=star W*Matrix.diagonal (fun j=>(hH.eigenvalues j:ℂ))*W := by
    nth_rw 1 [hH.spectral_theorem]
    unfold W
    simp only [StarMul.star_mul,star_star,V,mul_assoc];rfl
  rw [hDiag]
  simp_rw [diag_unitary_weight]
  calc
    _≤∑i:I,∑j:I,Complex.normSq (W j i)*|hH.eigenvalues j|^p:=by
      apply Finset.sum_le_sum
      intro i hi
      exact weighted_abs_rpow_le hp (fun j=>Complex.normSq (W j i)) _ (fun j=>Complex.normSq_nonneg _) (unitary_weight_col W hW i)
    _=∑j:I,|hH.eigenvalues j|^p:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←Finset.sum_mul,unitary_weight_row W hW',one_mul]

def hermitianPNorm (p:ℝ) (H:Matrix I I ℂ) (hH:H.IsHermitian) : ℝ :=
  finiteRealPNorm p hH.eigenvalues

theorem hermitianPNorm_triangle (A B:Matrix I I ℂ) (hA:A.IsHermitian) (hB:B.IsHermitian)
    {p:ℝ} (hp:1≤p) :
    hermitianPNorm p (A+B) (hA.add hB)≤hermitianPNorm p A hA+hermitianPNorm p B hB := by
  let h:=hA.add hB
  let U:Matrix I I ℂ:=h.eigenvectorUnitary
  have hU:star U*U=1:=unitary.star_mul_self_of_mem (SetLike.coe_mem h.eigenvectorUnitary)
  have hU':U*star U=1:=unitary.mul_star_self_of_mem (SetLike.coe_mem h.eigenvectorUnitary)
  let x:I→ℝ:=fun i=>Complex.re ((star U*A*U) i i)
  let y:I→ℝ:=fun i=>Complex.re ((star U*B*U) i i)
  have hDiag:star U*(A+B)*U=Matrix.diagonal (fun i=>(h.eigenvalues i:ℂ)) := by
    nth_rw 1 [h.spectral_theorem]
    change star U*(U*Matrix.diagonal (fun i=>(h.eigenvalues i:ℂ))*star U)*U=_
    rw [←mul_assoc (star U),←mul_assoc (star U),hU,one_mul,mul_assoc,hU,mul_one]
  have hAdd:x+y=h.eigenvalues := by
    funext i
    have he:=congrArg (fun M:Matrix I I ℂ=>Complex.re (M i i)) hDiag
    simp only [mul_add,add_mul,Matrix.add_apply,Complex.add_re,Matrix.diagonal_apply_eq,Complex.ofReal_re] at he
    exact he
  have hx:finiteRealPNorm p x≤hermitianPNorm p A hA:=by
    unfold finiteRealPNorm hermitianPNorm
    exact Real.rpow_le_rpow (Finset.sum_nonneg (fun i hi=>Real.rpow_nonneg (abs_nonneg _) _))
      (hermitian_diag_p_budget A hA U hU hU' hp) (by positivity :0≤1/p)
  have hy:finiteRealPNorm p y≤hermitianPNorm p B hB:=by
    unfold finiteRealPNorm hermitianPNorm
    exact Real.rpow_le_rpow (Finset.sum_nonneg (fun i hi=>Real.rpow_nonneg (abs_nonneg _) _))
      (hermitian_diag_p_budget B hB U hU hU' hp) (by positivity :0≤1/p)
  change finiteRealPNorm p h.eigenvalues≤_
  rw [←hAdd]
  exact (finiteRealPNorm_triangle hp x y).trans (add_le_add hx hy)

end
end R407
