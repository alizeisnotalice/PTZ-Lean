import R324.GreedyJumpComparison
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Pointwise layer representation with true dyadic upper brackets. -/
lemma dyadic_pow_majorant (d lam r:ℝ)(hd:0≤d)(hlam:0<lam)(hr:0<r):
  ENNReal.ofReal (d^r)≤
    (if 0<d then ENNReal.ofReal ((2*lam)^r) else 0)+
    ∑'k:ℕ,if ((2:ℝ)^k)*lam<d then ENNReal.ofReal (((2:ℝ)^(k+1)*lam)^r) else 0:=by
  by_cases hd0:d=0
  · simp [hd0,Real.zero_rpow hr.ne']
  by_cases h:d≤2*lam
  · rw [if_pos (lt_of_le_of_ne hd (Ne.symm hd0))]
    exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hd h hr.le)).trans le_self_add
  have hEx:∃k:ℕ,d≤2^k*lam:=by
    obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (d/lam) (by norm_num:1<(2:ℝ))
    exact ⟨k,(div_lt_iff₀ hlam).mp hk |>.le⟩
  let k:=Nat.find hEx
  have hk:d≤2^k*lam:=Nat.find_spec hEx
  have hkpos:0<k:=by
    by_contra h0
    have he:k=0:=by omega
    rw [he,pow_zero,one_mul] at hk
    linarith
  have hp:2^(k-1)*lam<d:=lt_of_not_ge (Nat.find_min hEx (by omega))
  have hterm:ENNReal.ofReal (d^r)≤
      (if ((2:ℝ)^(k-1))*lam<d then ENNReal.ofReal (((2:ℝ)^((k-1)+1)*lam)^r) else 0):=by
    rw [if_pos hp,Nat.sub_add_cancel (by omega)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hd hk hr.le)
  exact hterm.trans ((ENNReal.le_tsum (k-1)).trans le_add_self)

/-- Actual greedy power bound, uniformly in finite time-set cardinality.
No interpolation or norm equivalence is assumed. -/
theorem finite_greedy_variation_power_bound (a:Time N→E){lam r:ℝ}(hlam:0<lam)(hr:0<r):
    finiteVariationPower (greedyApprox a lam) r ≤
      ENNReal.ofReal ((2*lam)^r)*(finiteJumpCount a lam:ℝ≥0∞)+
      ∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^(k+1)*lam)^r)*
        (finiteJumpCount a (((2:ℝ)^k)*lam):ℝ≥0∞):=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hSm
  have hS:DisjointFamily S:=(Finset.mem_filter.mp hSm).2
  let d:Interval N→ℝ:=fun p=>‖greedyApprox a lam p.2-greedyApprox a lam p.1‖
  let b:ℝ≥0∞:=ENNReal.ofReal ((2*lam)^r)
  let c:ℕ→ℝ≥0∞:=fun k=>ENNReal.ofReal (((2:ℝ)^(k+1)*lam)^r)
  calc
   (∑p∈S,ENNReal.ofReal (d p^r)) ≤
      ∑p∈S,((if 0<d p then b else 0)+∑'k:ℕ,if ((2:ℝ)^k)*lam<d p then c k else 0):=by
      apply Finset.sum_le_sum
      intro p hp
      exact dyadic_pow_majorant _ _ _ (norm_nonneg _) hlam hr
   _= (∑p∈S,if 0<d p then b else 0)+
       ∑'k:ℕ,∑p∈S,if ((2:ℝ)^k)*lam<d p then c k else 0:=by
      rw [Finset.sum_add_distrib]
      congr 1
      clear hS hSm
      induction S using Finset.induction_on with
      | empty=>simp
      | @insert p S hp ih=>
        simp only [Finset.sum_insert hp]
        rw [ih,ENNReal.tsum_add]
   _≤ _:=by
      apply add_le_add
      · rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_left' (by exact_mod_cast greedy_nonzero_filter_le a lam hS) _
      · apply ENNReal.tsum_le_tsum
        intro k
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_left' (by exact_mod_cast greedy_filter_le_jumpCount a lam _ (by positivity) hS) _
end
end R324
