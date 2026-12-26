import R324.ActualAnnularAtomBudget
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1500000
theorem actual_annular_atom_log_budget_of_le {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0)(S:Finset ℤ)(ξ:Plane)(m:ℕ)(A:ℝ≥0∞)
    (hLA:annularL1 K≤A)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤
      2*A+((3*m:ℕ):ℝ≥0∞)*A+A*(1-annularHighRatio)⁻¹:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [annularSymbol_at_zero hmK hK hZero]
  have hξpos:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  apply dyadic_middle_budget (k:=k)
  · exact fun j hj=>(annularSymbol_relative_low hmK hK hZero hξpos hk2 hj).trans (mul_le_mul_right' hLA _)
  · exact fun j _ _=>(annularSymbol_uniform hmK hK hξpos).trans hLA
  · intro j hj
    have hjk:k≤j:=by omega
    have he:(j-k).toNat=3*m+(j-k-((3*m:ℕ):ℤ)).toNat:=by omega
    calc
      _≤annularL2 K*annularHighRatio^((j-k).toNat):=annularSymbol_relative_high hmK hK hξpos hk1 hjk
      _≤((2:ℝ≥0∞)^m*A)*annularHighRatio^((j-k).toNat):=mul_le_mul_right' hAtom _
      _=A*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat):=by
        rw [he,pow_add,show ((2:ℝ≥0∞)^m*A)*(annularHighRatio^(3*m)*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat))=
          ((2:ℝ≥0∞)^m*annularHighRatio^(3*m))*A*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat) by ac_rfl,
          annular_ratio_cancel,one_mul]
end
end R324
