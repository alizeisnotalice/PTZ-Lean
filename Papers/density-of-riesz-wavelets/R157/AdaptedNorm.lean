import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace R157
open Set Filter Real Finset
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1200000
abbrev X (d:ℕ):=EuclideanSpace ℝ (Fin d)
abbrev Aut (d:ℕ):=X d ≃L[ℝ] X d
variable {d:ℕ}

lemma aut_mul_apply (B C:Aut d)(x:X d):(B*C) x=B (C x):=rfl
lemma aut_inv_apply (B:Aut d)(x:X d):(B⁻¹) x=B.symm x:=rfl
lemma aut_pow_succ_apply (B:Aut d)(n:ℕ)(x:X d):(B^(n+1)) x=(B^n) (B x):=by
  rw [pow_succ,aut_mul_apply]
lemma aut_inv_pow (B:Aut d)(n:ℕ):(B⁻¹)^n=B^(-(n:ℤ)):=by rw [zpow_neg,zpow_natCast,inv_pow]

/-- Taking a finite sum over a sufficiently contracting power gives an
equivalent adapted norm, rather than requiring convergence of an
infinite series to define it. -/
def adaptedNorm (B:Aut d)(N:ℕ)(x:X d):ℝ:=∑i∈Finset.range N,‖((B⁻¹)^i) x‖
def adaptedC (B:Aut d)(N:ℕ):ℝ:=∑i∈Finset.range N,‖((B⁻¹)^i : Aut d).toContinuousLinearMap‖
lemma adaptedNorm_nonneg (B:Aut d)(N:ℕ)(x:X d):0≤adaptedNorm B N x:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
lemma adaptedNorm_lower (B:Aut d){N:ℕ}(hN:0<N)(x:X d):‖x‖≤adaptedNorm B N x:=by
  have h:=Finset.single_le_sum (s:=Finset.range N) (f:=fun i=>‖((B⁻¹)^i) x‖)
    (fun _ _=>norm_nonneg _) (Finset.mem_range.mpr hN)
  have h0:((1:Aut d) x)=x:=rfl
  rw [pow_zero,h0] at h
  exact h
lemma adaptedNorm_upper (B:Aut d)(N:ℕ)(x:X d):adaptedNorm B N x≤adaptedC B N*‖x‖:=by
  unfold adaptedNorm adaptedC
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i hi=>ContinuousLinearMap.le_opNorm ((B⁻¹)^i : Aut d).toContinuousLinearMap x)
lemma adaptedC_ge_one (B:Aut (d+1)){N:ℕ}(hN:0<N):1≤adaptedC B N:=by
  have h:=Finset.single_le_sum (s:=Finset.range N) (f:=fun i=>‖((B⁻¹)^i : Aut (d+1)).toContinuousLinearMap‖)
    (fun _ _=>norm_nonneg _) (Finset.mem_range.mpr hN)
  simpa [adaptedC] using h
lemma adaptedNorm_continuous (B:Aut d)(N:ℕ):Continuous (adaptedNorm B N):=
  continuous_finsetSum _ (fun i _=>((B⁻¹)^i).continuous.norm)
lemma adaptedNorm_smul (B:Aut d)(N:ℕ)(a:ℝ)(x:X d):adaptedNorm B N (a•x)=|a| * adaptedNorm B N x:=by
  unfold adaptedNorm
  simp_rw [map_smul,norm_smul,Real.norm_eq_abs]
  rw [Finset.mul_sum]
lemma adaptedNorm_neg (B:Aut d)(N:ℕ)(x:X d):adaptedNorm B N (-x)=adaptedNorm B N x:=by
  simp [adaptedNorm]
lemma adaptedNorm_sub (B:Aut d)(N:ℕ)(x y:X d):
    adaptedNorm B N (x-y)≤adaptedNorm B N x+adaptedNorm B N y:=by
  unfold adaptedNorm
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>by rw [map_sub];exact norm_sub_le _ _)

def adaptedRate (B:Aut d)(N:ℕ):ℝ:=1-1/(2*adaptedC B N)
lemma adaptedRate_pos (B:Aut (d+1)){N:ℕ}(hN:0<N):0<adaptedRate B N:=by
  unfold adaptedRate
  have hC:=adaptedC_ge_one B hN
  have h:1/(2*adaptedC B N)≤1/2:=by
    rw [div_le_iff₀ (by linarith:0<2*adaptedC B N)]
    linarith
  linarith
lemma adaptedRate_lt_one (B:Aut (d+1)){N:ℕ}(hN:0<N):adaptedRate B N<1:=by
  have hC:=adaptedC_ge_one B hN
  unfold adaptedRate
  have h:0<1/(2*adaptedC B N):=by positivity
  linarith
lemma adaptedNorm_contract (B:Aut (d+1)){N:ℕ}(hN:0<N)
    (h:∀x:X (d+1),‖((B⁻¹)^N) x‖≤‖x‖/2)(x:X (d+1)):
    adaptedNorm B N (B⁻¹ x)≤adaptedRate B N*adaptedNorm B N x:=by
  have hEq:adaptedNorm B N (B⁻¹ x)+‖x‖=adaptedNorm B N x+‖((B⁻¹)^N) x‖:=by
    unfold adaptedNorm
    simp_rw [←aut_pow_succ_apply]
    have h1:=Finset.sum_range_succ' (f:=fun i=>‖((B⁻¹)^i) x‖) N
    have h2:=Finset.sum_range_succ (f:=fun i=>‖((B⁻¹)^i) x‖) N
    have h0:‖((B⁻¹)^0) x‖=‖x‖:=by rw [pow_zero]; rfl
    rw [h0] at h1
    exact h1.symm.trans h2
  have hU:=adaptedNorm_upper B N x
  have hC:=adaptedC_ge_one B hN
  have hB:adaptedNorm B N x/(2*adaptedC B N)≤‖x‖/2:=by
    apply (div_le_iff₀ (by linarith:0<2*adaptedC B N)).2
    convert hU using 1
    ring
  unfold adaptedRate
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith [h x]
lemma adaptedNorm_contract_pow (B:Aut (d+1)){N:ℕ}(hN:0<N)
    (h:∀x:X (d+1),‖((B⁻¹)^N) x‖≤‖x‖/2)(k:ℕ)(x:X (d+1)):
    adaptedNorm B N (((B⁻¹)^k) x)≤(adaptedRate B N)^k*adaptedNorm B N x:=by
  induction k with
  |zero=> simp only [pow_zero,one_mul];exact le_rfl
  |succ k ih=>
    rw [pow_succ',aut_mul_apply,pow_succ',mul_assoc]
    exact (adaptedNorm_contract B hN h _).trans (mul_le_mul_of_nonneg_left ih (adaptedRate_pos B hN).le)
lemma inversePow_norm_le (B:Aut (d+1)){N:ℕ}(hN:0<N)
    (h:∀x:X (d+1),‖((B⁻¹)^N) x‖≤‖x‖/2)(k:ℕ)(x:X (d+1)):
    ‖((B⁻¹)^k) x‖≤(adaptedRate B N)^k*adaptedC B N*‖x‖:=by
  refine (adaptedNorm_lower B hN _).trans ((adaptedNorm_contract_pow B hN h k x).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (adaptedNorm_upper B N x) (pow_nonneg (adaptedRate_pos B hN).le _)

end
end R157
