import R324.ActualHeatBoundarySymbol
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_localized_total_symbol_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ)(ξ:Plane):
    ENNReal.ofReal ‖localizedTotalSymbol K S h ξ‖≤64*A*offsetFactor m h:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [localizedTotalSymbol,localizedAnnularSymbol_zero]
  have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  have hC:1≤frequencySize k ξ∧frequencySize k ξ<2:=⟨hk1,hk2⟩
  unfold localizedTotalSymbol
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  have hh:=centered_geometric_sum (fun j=>ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖)
    (16*A*offsetFactor m h) (k+h) S (fun j=>actual_localized_annular_symbol_bound hmK hK hZero m A hLA hAtom hξp hC j h)
  exact hh.trans_eq (by ring)

theorem actual_localized_boundary_squared_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S L:Finset ℤ)(h:ℤ)(ξ:Plane):
    ∑l∈L,ENNReal.ofReal (‖localizedBoundarySymbol K S h l ξ‖^2)≤(320*A*offsetFactor m h)^2:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [localizedBoundarySymbol,localizedTotalSymbol,localizedTailSymbol,localizedAnnularSymbol_zero]
  have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  have hC:1≤frequencySize k ξ∧frequencySize k ξ<2:=⟨hk1,hk2⟩
  let B:=16*A*offsetFactor m h
  have hP:∀l,ENNReal.ofReal (‖localizedBoundarySymbol K S h l ξ‖^2)≤(10*B)^2*halfGeom^dyadicDistance l (k+h):=by
    intro l
    have hh:=actual_localized_boundary_geometric K S h l ξ hξp hC B
      (fun j=>actual_localized_annular_symbol_bound hmK hK hZero m A hLA hAtom hξp hC j h)
    have h2:=pow_le_pow_left' hh 2
    rw [←ENNReal.ofReal_pow (norm_nonneg _),mul_pow,←pow_mul,mul_comm (dyadicDistance l (k+h)) 2] at h2
    exact h2.trans (mul_le_mul_left' (halfGeom_pow_le (by omega)) _)
  have hh:=centered_geometric_sum _ ((10*B)^2) (k+h) L hP
  exact hh.trans_eq (by unfold B;ring)
end
end R324
