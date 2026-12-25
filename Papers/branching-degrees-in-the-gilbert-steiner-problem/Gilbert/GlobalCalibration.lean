import Gilbert.Compress
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {d k : ℕ}

theorem sinkBoundary_eval (z : Space d) (x : Fin k→Space d) (m : Fin k→ℝ) (y : Space d) :
    Network.sinkBoundary z x m y = (∑ i,if x i=y then m i else 0) -
    (if z=y then ∑ i,m i else 0) := by
  classical
  by_cases h : z=y <;> simp only [Network.sinkBoundary,Finsupp.finset_sum_apply,Finsupp.smul_apply,
    Finsupp.sub_apply,Finsupp.single_apply,smul_eq_mul,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_sub_distrib,if_pos,if_neg,h,ite_true,ite_false,Finset.sum_const_zero]

/-- The calibration applies against ALL finite simple geometric competitors,
not just trees and not just competitors endowed with a routing certificate. -/
theorem global_calibration (G : Network d) (z : Space d) (x e : Fin k→Space d) (m : Fin k→ℝ)
    (kpos : 0<k) (mpos : ∀ i,0 < m i) (sep : ∀ i,x i≠z) {p : ℝ} (hp : 0<p) (hp' : p<1)
    (B : G.boundary=Network.sinkBoundary z x m)
    (test : ∀ I : Finset (Fin k), ‖∑ i ∈ I,m i^p • e i‖ ≤ (∑ i ∈ I,m i)^p) :
    ∑ i,m i^p*⟪e i,x i-z⟫ ≤ G.cost p := by
  classical
  obtain ⟨H,hB,cost,ind⟩ := G.exists_independent_network hp hp'
  have eq : H.boundary=Network.sinkBoundary z x m := hB.trans B
  have posSum : 0<∑ i,m i := Finset.sum_pos' (fun i _ => (mpos i).le)
    ⟨⟨0,kpos⟩,Finset.mem_univ _,mpos _⟩
  have source : H.IsOnlySource z := by
    constructor
    · rw [eq,sinkBoundary_eval]
      simpa [sep] using posSum
    · intro y yz
      rw [eq,sinkBoundary_eval,if_neg (Ne.symm yz),sub_zero]
      exact Finset.sum_nonneg (fun i _ => by split_ifs <;> first | exact (mpos i).le | exact le_rfl)
  have sinks (i : Fin k) : 0<H.boundary (x i) := by
    rw [eq,sinkBoundary_eval,if_neg (sep i).symm,sub_zero]
    apply Finset.sum_pos'
    · intro j _; split_ifs <;> first | exact (mpos _).le | exact le_rfl
    · exact ⟨i,Finset.mem_univ _,by simpa using mpos i⟩
  exact ((H.routing_of_injective z x m ind source sinks eq).calibration e p test).trans cost
end GS
