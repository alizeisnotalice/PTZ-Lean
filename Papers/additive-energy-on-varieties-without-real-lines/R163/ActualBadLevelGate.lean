import R163.ActualCrossingResultant

namespace R163.Actual
open Set Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def badLevels (A B C:Polynomial ℂ) : Set ℝ :=
    Complex.ofReal ⁻¹' (A.eval '' ({t:ℂ|A.derivative.eval t=0}∪{t:ℂ|B.eval t=0}∪{t:ℂ|C.eval t=0}))

theorem complexRoots_finite (P:Polynomial ℂ) (hP:P≠0):
    ({t:ℂ|P.eval t=0}:Set ℂ).Finite := by
  classical
  have hset : {a:ℂ|P.eval a=0}=(P.roots.toFinset:Set ℂ) := by
    ext a; simp [Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  rw [hset];exact Finset.finite_toSet _

theorem badLevels_finite (A B C:Polynomial ℂ) (hA:0<A.natDegree) (hB:B≠0) (hC:C≠0):
    (badLevels A B C).Finite := by
  have hAd:A.derivative≠0:=by
    intro H
    have hh:=Polynomial.natDegree_eq_zero_of_derivative_eq_zero H
    omega
  exact (((complexRoots_finite _ hAd).union (complexRoots_finite _ hB)).union (complexRoots_finite _ hC)).image _ |>.preimage Complex.ofReal_injective.injOn

theorem outside_badLevels (A B C:Polynomial ℂ) {ε:ℝ} (hε:ε∉badLevels A B C)
    {a:ℂ} (ha:a≠0) :
    ∀ t:ℂ,(Polynomial.C a⁻¹*(A-Polynomial.C (ε:ℂ))).eval t=0→
      (Polynomial.C a⁻¹*(A-Polynomial.C (ε:ℂ))).derivative.eval t≠0 ∧
      B.eval t≠0 ∧ C.eval t≠0 := by
  intro t ht
  have ha':a⁻¹≠0:=inv_ne_zero ha
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub, mul_eq_zero,ha',false_or,sub_eq_zero] at ht
  have hnot:t∉({t:ℂ|A.derivative.eval t=0}∪{t:ℂ|B.eval t=0}∪{t:ℂ|C.eval t=0}) := fun h=>hε ⟨t,h,ht⟩
  simp only [mem_union,mem_setOf_eq,not_or] at hnot
  simp only [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,Polynomial.derivative_sub,sub_zero,Polynomial.eval_mul,Polynomial.eval_C,mul_ne_zero_iff,ha',true_and]
  exact ⟨⟨ha',hnot.1.1⟩,hnot.1.2,hnot.2⟩

theorem normalized_eval_specialized {n:ℕ} (A:Polynomial (CoordRing n)) (a:ℂ) (ε:ℝ) (z:ComplexCoords n) :
    (Polynomial.C (MvPolynomial.C a⁻¹)*(A-Polynomial.C (MvPolynomial.C (ε:ℂ)))).map (MvPolynomial.eval z)=
      Polynomial.C a⁻¹*((A.map (MvPolynomial.eval z))-Polynomial.C (ε:ℂ)) := by
  simp

end
end R163.Actual
