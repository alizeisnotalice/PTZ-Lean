import R157.HardyParsevalRows
import Mathlib.Analysis.Normed.Operator.Banach
namespace R157
open Set Filter Metric
open scoped Topology ENNReal lp BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
variable {E F:Type*}
variable [NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][InnerProductSpace ℂ F][CompleteSpace F]

/-- The true adjoint of a causal multiplier on a single monomial has
a finite coefficient expansion. -/
theorem toeplitz_adjoint_single_sum (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T)(i:ℕ)(v:F):
    T.adjoint (lp.single 2 i v)=
      ∑j∈Finset.range (i+1),lp.single 2 j ((P (i-j)).adjoint v):=by
  classical
  apply lp.ext
  funext j
  change (T.adjoint (lp.single 2 i v)) j=
    (∑k∈Finset.range (i+1),lp.single 2 k ((P (i-k)).adjoint v)) j
  rw [toeplitz_adjoint_rows P T hT,lp.coeFn_sum,Finset.sum_apply]
  by_cases h:j ≤ i
  · rw [if_pos h]
    rw [Finset.sum_eq_single j]
    · exact (lp.single_apply_self (E:=fun _:ℕ=>E) 2 j _).symm
    · intro k hk hkj
      exact lp.single_apply_ne 2 k _ hkj.symm
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    exact lp.single_apply_ne 2 k _ (by have :=Finset.mem_range.mp hk;omega)

/-- Actual coefficientwise convergence of any bounded causal operators
gives strong convergence of the adjoints on polynomial tests; no
uniform operator convergence or boundary identification is needed. -/
theorem toeplitz_adjoint_single_tendsto
    (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (Pj:ℕ→ℕ→E→L[ℂ]F)(Tj:ℕ→HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T)(hTj:∀k,ToeplitzColumns (Pj k) (Tj k))
    (hP:∀j,Tendsto (fun k=>Pj k j) atTop (𝓝 (P j)))
    (i:ℕ)(v:F):
    Tendsto (fun k=>(Tj k).adjoint (lp.single 2 i v)) atTop
      (𝓝 (T.adjoint (lp.single 2 i v))):=by
  have hS:∀k,(Tj k).adjoint (lp.single 2 i v)=∑j∈Finset.range (i+1),lp.single 2 j ((Pj k (i-j)).adjoint v):=
    fun k=>toeplitz_adjoint_single_sum (Pj k) (Tj k) (hTj k) i v
  simp_rw [hS,toeplitz_adjoint_single_sum P T hT i v]
  apply tendsto_finsetSum
  intro j hj
  have H: Tendsto (fun k=>(Pj k (i-j)).adjoint) atTop (𝓝 ((P (i-j)).adjoint)):=
    ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp (hP (i-j))
  have hV:Tendsto (fun k=>(Pj k (i-j)).adjoint v) atTop (𝓝 ((P (i-j)).adjoint v)):=by
    simpa only [Function.comp_def,ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℂ E v).continuous.continuousAt.tendsto.comp H
  have hCont:Continuous (fun v:E=>(lp.single 2 j v:HardySeq E)):=
    (lp.isometry_single (E:=fun _:ℕ=>E) (p:=2) j).continuous
  exact hCont.continuousAt.tendsto.comp hV

/-- Polynomial H² solvability with one uniform preimage bound implies
the full Hardy adjoint lower bound, after coefficientwise radial
limit. This is the actual Hilbert dual receiver for the forthcoming
analytic correction; the conclusion is stronger than bounded
solutions for an individual test. -/
theorem toeplitz_lower_from_polynomial_preimages
    (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (Pj:ℕ→ℕ→E→L[ℂ]F)(Tj:ℕ→HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T)(hTj:∀k,ToeplitzColumns (Pj k) (Tj k))
    (hP:∀j,Tendsto (fun k=>Pj k j) atTop (𝓝 (P j)))
    (C:ℝ)(hC:0<C)
    (hPre:∀ k N:ℕ,∀y:HardySeq F,
      ∃x:HardySeq E,Tj k x=(∑i∈Finset.range N,lp.single 2 i (y i))∧
       ‖x‖≤C*‖∑i∈Finset.range N,lp.single 2 i (y i)‖):
    ∀y:HardySeq F,C⁻¹*‖y‖≤‖T.adjoint y‖:=by
  intro y
  let q:=fun N=>∑i∈Finset.range N,lp.single 2 i (y i)
  have hL:∀N,C⁻¹*‖q N‖≤‖T.adjoint (q N)‖:=by
    intro N
    have hAdj:Tendsto (fun k=>(Tj k).adjoint (q N)) atTop (𝓝 (T.adjoint (q N))):=by
      simp only [q,map_sum]
      apply tendsto_finsetSum
      intro i hi
      exact toeplitz_adjoint_single_tendsto P T Pj Tj hT hTj hP i (y i)
    have hApprox:∀k,C⁻¹*‖q N‖≤‖(Tj k).adjoint (q N)‖:=by
      intro k
      by_cases h:q N=0
      · simp [h]
      obtain ⟨x,hx,hNx⟩:=hPre k N y
      change Tj k x=q N at hx
      change ‖x‖≤C*‖q N‖ at hNx
      have hPair:‖q N‖^2≤(C*‖q N‖)*‖(Tj k).adjoint (q N)‖:=by
        calc
          ‖q N‖^2=‖inner ℂ (Tj k x) (q N)‖:=by
            rw [hx,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm]
          _=‖inner ℂ x ((Tj k).adjoint (q N))‖:=by rw [ContinuousLinearMap.adjoint_inner_right]
          _≤‖x‖*‖(Tj k).adjoint (q N)‖:=norm_inner_le_norm _ _
          _≤_:=mul_le_mul_of_nonneg_right hNx (norm_nonneg _)
      have hPos:0<‖q N‖:=norm_pos_iff.mpr h
      rw [←div_eq_inv_mul,div_le_iff₀ hC]
      have H:‖q N‖*‖q N‖≤(‖(Tj k).adjoint (q N)‖*C)*‖q N‖:=by
        simpa only [pow_two,mul_comm,mul_left_comm,mul_assoc] using hPair
      exact le_of_mul_le_mul_right H hPos
    exact ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hAdj)
      (Eventually.of_forall hApprox)
  have hQ:Tendsto q atTop (𝓝 y):=(lp.hasSum_single (by norm_num:(2:ℝ≥0∞) ≠ ⊤) y).tendsto_sum_nat
  have hLeft:Tendsto (fun N=>C⁻¹*‖q N‖) atTop (𝓝 (C⁻¹*‖y‖)):=
    (continuous_norm.continuousAt.tendsto.comp hQ).const_mul _
  have hRight:Tendsto (fun N=>‖T.adjoint (q N)‖) atTop (𝓝 ‖T.adjoint y‖):=
    continuous_norm.continuousAt.tendsto.comp (T.adjoint.continuous.continuousAt.tendsto.comp hQ)
  exact le_of_tendsto_of_tendsto hLeft hRight (Eventually.of_forall hL)
end
end R157
