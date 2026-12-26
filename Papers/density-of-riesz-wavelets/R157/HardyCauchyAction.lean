import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
namespace R157
open Set Filter Finset
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][NormedSpace ℂ F][CompleteSpace F]

def actionConvolution (P:ℕ→E→L[ℂ]F)(a:ℕ→E)(n:ℕ):F:=
  ∑j∈Finset.range (n+1),P j (a (n-j))

/-- Genuine bilinear Cauchy product for a sequence of continuous
linear maps acting on a sequence of vectors. All rearrangements are
justified by actual absolute summability, not an assumed multiplier. -/
theorem action_cauchy_product (P:ℕ→E→L[ℂ]F)(a:ℕ→E)
    (hP:Summable (fun j=>‖P j‖))(hA:Summable (fun j=>‖a j‖)):
    Summable (fun n=>‖actionConvolution P a n‖)∧
    (∑'j,P j) (∑'j,a j)=∑'n,actionConvolution P a n:=by
  have hB:Summable (fun u:ℕ×ℕ=>‖P u.1‖*‖a u.2‖):=by
    apply (summable_prod_of_nonneg (fun u=>mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    constructor
    · intro j
      change Summable (fun y:ℕ=>‖P j‖*‖a y‖)
      exact Summable.mul_left (‖P j‖) hA
    · simp_rw [tsum_mul_left]
      exact Summable.mul_right _ hP
  have hPN:Summable (fun u:ℕ×ℕ=>‖P u.1 (a u.2)‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun u=>(P u.1).le_opNorm (a u.2)) hB
  have hF:Summable (fun u:ℕ×ℕ=>P u.1 (a u.2)):=hPN.of_norm
  let e:((Σ n:ℕ,Finset.HasAntidiagonal.antidiagonal n)≃ℕ×ℕ):=Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hSigN:Summable (fun u:(Σ n:ℕ,Finset.HasAntidiagonal.antidiagonal n)=>‖P (u.2:ℕ×ℕ).1 (a (u.2:ℕ×ℕ).2)‖):=
    e.summable_iff.mpr hPN
  have hSig:Summable (fun u:(Σ n:ℕ,Finset.HasAntidiagonal.antidiagonal n)=>P (u.2:ℕ×ℕ).1 (a (u.2:ℕ×ℕ).2)):=hSigN.of_norm
  have hSumN:Summable (fun n:ℕ=>∑kl∈Finset.HasAntidiagonal.antidiagonal n,‖P kl.1 (a kl.2)‖):=by
    conv => enter [1,_];rw [←Finset.sum_finset_coe,←tsum_fintype (L:=.unconditional _)]
    exact hSigN.sigma' (fun n=>(hasSum_fintype _).summable)
  constructor
  · apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_ ) hSumN
    rw [actionConvolution,←Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k=>P j (a k))]
    exact norm_sum_le _ _
  · have hR:∀j,(∑'k,P j (a k))=P j (∑'k,a k):=
      fun j=>((hA.of_norm.hasSum).mapL (P j)).tsum_eq
    have hLeft:(∑'j,P j) (∑'k,a k)=∑'j,∑'k,P j (a k):=by
      rw [show (∑'j,P j) (∑'k,a k)=∑'j,P j (∑'k,a k) from
        ((hP.of_norm.hasSum).mapL (ContinuousLinearMap.apply ℂ F (∑'k,a k))).tsum_eq.symm]
      simp_rw [hR]
    rw [hLeft,←hF.tsum_prod' (fun j=>(hA.of_norm.hasSum.mapL (P j)).summable)]
    rw [←e.tsum_eq (fun u:ℕ×ℕ=>P u.1 (a u.2))]
    change (∑' u:(Σ n:ℕ,Finset.HasAntidiagonal.antidiagonal n),P (u.2:ℕ×ℕ).1 (a (u.2:ℕ×ℕ).2))=_
    conv_rhs => enter [1,n];rw [actionConvolution,←Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k=>P j (a k)),←Finset.sum_finset_coe,←tsum_fintype (L:=.unconditional _)]
    exact hSig.tsum_sigma' (fun n=>(hasSum_fintype _).summable)

lemma weighted_actionConvolution (P:ℕ→E→L[ℂ]F)(a:ℕ→E)(z:ℂ)(n:ℕ):
    actionConvolution (fun j=>z^j•P j) (fun j=>z^j•a j) n=z^n•actionConvolution P a n:=by
  unfold actionConvolution
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j≤n:=by have :=Finset.mem_range.mp hj;omega
  rw [ContinuousLinearMap.smul_apply,map_smul,smul_smul,←pow_add,Nat.add_sub_of_le hj']

/-- Real-radius absolute summability of the true weighted convolution.
The statement is available uniformly on every smaller disk. -/
theorem weighted_action_absolute (P:ℕ→E→L[ℂ]F)(a:ℕ→E){r:ℝ}(hr:0≤r)
    (hP:Summable (fun j=>‖P j‖*r^j))(hA:Summable (fun j=>‖a j‖*r^j)):
    Summable (fun j=>‖actionConvolution P a j‖*r^j):=by
  have hP':Summable (fun j=>‖((r:ℂ)^j)•P j‖):=by
    simpa [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_comm] using hP
  have hA':Summable (fun j=>‖((r:ℂ)^j)•a j‖):=by
    simpa [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_comm] using hA
  have h:Summable (fun j=>‖actionConvolution (fun j=>((r:ℂ)^j)•P j)
      (fun j=>((r:ℂ)^j)•a j) j‖):=(action_cauchy_product _ _ hP' hA').1
  simpa [weighted_actionConvolution,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_comm] using h
end
end R157
