import R407.GPPWSchattenProduct
import Mathlib.Analysis.MeanInequalities
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]
local instance : DecidableEq (I⊕I) := Classical.decEq _

lemma gppw_trace_hermitian_holder (A B:Matrix I I ℂ) (hA:A.IsHermitian) (hB:B.IsHermitian)
    {p q:ℝ} (hpq:p.HolderConjugate q):
    |Complex.re (Matrix.trace (A*B))|≤hermitianPNorm p A hA*hermitianPNorm q B hB:=by
  let U:Matrix I I ℂ:=hA.eigenvectorUnitary
  have hU:star U*U=1:=unitary.star_mul_self_of_mem (SetLike.coe_mem hA.eigenvectorUnitary)
  have hU':U*star U=1:=unitary.mul_star_self_of_mem (SetLike.coe_mem hA.eigenvectorUnitary)
  let x:I→ℝ:=hA.eigenvalues
  let y:I→ℝ:=fun i=>Complex.re ((star U*B*U) i i)
  have htrace:Complex.re (Matrix.trace (A*B))=∑ i,x i*y i:=by
    nth_rw 1 [hA.spectral_theorem]
    change Complex.re (Matrix.trace ((U*Matrix.diagonal (fun i=>(x i:ℂ))*star U)*B))=_
    rw [mul_assoc,mul_assoc,Matrix.trace_mul_comm]
    simp only [mul_assoc]
    unfold Matrix.trace Matrix.diag
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diagonal_mul]
    simp [y,Complex.mul_re,mul_assoc]
  have hdiag:finiteRealPNorm q y≤hermitianPNorm q B hB:=by
    unfold finiteRealPNorm hermitianPNorm
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _=>Real.rpow_nonneg (abs_nonneg _) _)
      (hermitian_diag_p_budget B hB U hU hU' hpq.symm.lt.le) (div_nonneg zero_le_one hpq.symm.pos.le)
  rw [htrace]
  calc
    _≤∑ i,|x i| *|y i|:=by simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i:I=>x i*y i) Finset.univ
    _≤finiteRealPNorm p x*finiteRealPNorm q y:=by
      unfold finiteRealPNorm
      let ep:=ENNReal.ofReal p
      let eq:=ENNReal.ofReal q
      have hep:ep.toReal=p:=ENNReal.toReal_ofReal hpq.pos.le
      have heq:eq.toReal=q:=ENNReal.toReal_ofReal hpq.symm.pos.le
      let X:lp (fun _ : I=>ℝ) ep:=⟨x,memℓp_gen ((hasSum_fintype _).summable)⟩
      let Y:lp (fun _ : I=>ℝ) eq:=⟨y,memℓp_gen ((hasSum_fintype _).summable)⟩
      have hh:=lp.tsum_mul_le_mul_norm' (show ep.toReal.HolderConjugate eq.toReal by rwa [hep,heq]) X Y
      simp only [lp.norm_eq_tsum_rpow (by rw [hep];exact hpq.pos),lp.norm_eq_tsum_rpow (by rw [heq];exact hpq.symm.pos),hep,heq,tsum_fintype,Real.norm_eq_abs] at hh
      exact hh
    _≤_:=mul_le_mul_of_nonneg_left hdiag (by unfold finiteRealPNorm;positivity)

lemma gppw_trace_dilation_pair (A B:Matrix I I ℂ):
    Complex.re (Matrix.trace (hermitianDilation A*hermitianDilation B))=
      2*Complex.re (Matrix.trace (star A*B)):=by
  rw [hermitianDilation,hermitianDilation,Matrix.fromBlocks_multiply]
  simp only [zero_mul,mul_zero,zero_add,add_zero,trace_pairBlock,Complex.add_re]
  have h:Matrix.trace (A*star B)=star (Matrix.trace (star A*B)):=by
    change Matrix.trace (A*Bᴴ)=star (Matrix.trace (Aᴴ*B))
    rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm]
  rw [h]
  simp [Complex.star_def]
  ring

lemma gppw_trace_pair_real_bound (A B:Matrix I I ℂ) {p q:ℝ} (hpq:p.HolderConjugate q):
    |Complex.re (Matrix.trace (star A*B))|≤finiteSchatten p A*finiteSchatten q B:=by
  have hh:=gppw_trace_hermitian_holder (I:=I⊕I) (hermitianDilation A) (hermitianDilation B)
    (hermitianDilation_self A) (hermitianDilation_self B) hpq
  rw [gppw_trace_dilation_pair,hermitianDilation_norm A hpq.pos,hermitianDilation_norm B hpq.symm.pos,
    abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at hh
  have hsum:1/p+1/q=1:=by simpa only [one_div] using hpq.inv_add_inv_eq_one
  have hf:(2:ℝ)^(1/p)*(2:ℝ)^(1/q)=2:=by rw [←Real.rpow_add (by norm_num:0<(2:ℝ)),hsum,Real.rpow_one]
  nlinarith [show (2:ℝ)^(1/p)*finiteSchatten p A*(2^(1/q)*finiteSchatten q B)=2*(finiteSchatten p A*finiteSchatten q B) by
    calc
      _=(2^(1/p)*2^(1/q))*(finiteSchatten p A*finiteSchatten q B):=by ring
      _=_:=by rw [hf]]

theorem gppw_trace_pair_bound (A B:Matrix I I ℂ) {p q:ℝ} (hpq:p.HolderConjugate q):
    ‖Matrix.trace (star A*B)‖≤2*finiteSchatten p A*finiteSchatten q B:=by
  have hr:=gppw_trace_pair_real_bound A B hpq
  have hi:=gppw_trace_pair_real_bound (Complex.I•A) B hpq
  rw [finiteSchatten_smul _ _ hpq.pos,Complex.norm_I,one_mul,star_smul,Matrix.smul_mul,Matrix.trace_smul] at hi
  have he:Complex.re (star Complex.I • Matrix.trace (star A*B))=Complex.im (Matrix.trace (star A*B)):=by
    simp [Complex.star_def,smul_eq_mul,Complex.mul_re]
  rw [he] at hi
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

#print axioms gppw_trace_pair_bound
end
end R407
