import R324.ActualCircularEnergySymbol
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1600000

lemma circularEnergy_uniform {K:Circle→ℂ}(hK:Integrable K circleProb){R:ℝ}{ξ:Plane}(hξ:0<‖ξ‖):
    ENNReal.ofReal (circularEnergySymbol K R ξ)≤circularEnergyL1 K:=by
  rw [circularEnergySymbol_phase_eq _ _ _ hξ]
  refine (ENNReal.ofReal_le_ofReal (phaseEnergy_bound hK _ _)).trans ?_
  unfold circularEnergyL1 annularL1
  rw [ENNReal.ofReal_pow (integral_nonneg fun _=>norm_nonneg _)]
  exact le_mul_of_one_le_left' (by norm_num)

lemma circularEnergy_ratio_cancel (m:ℕ):
    (2:ℝ≥0∞)^m*circularEnergyRatio^(8*m)=1:=by
  unfold circularEnergyRatio
  rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_pow (by norm_num),←ENNReal.ofReal_mul (by positivity)]
  have he:((2:ℝ)^(-1/8:ℝ))^(8*m)=(2:ℝ)^(-(m:ℝ)):=by
    rw [←Real.rpow_natCast ((2:ℝ)^(-1/8:ℝ)) (8*m),←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    congr 1
    push_cast
    ring
  rw [he,Real.rpow_neg (by norm_num:0≤(2:ℝ)),Real.rpow_natCast,mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem actual_circular_energy_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤
      2*circularEnergyL1 K+circularEnergyL2 K*(1-circularEnergyRatio)⁻¹:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [circularEnergySymbol_at_zero hZero]
  have hξpos:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  exact dyadic_two_tail_sum _ S k _ _ _
    (fun j hj=>circularEnergy_relative_low hK hZero hξpos hk2 hj)
    (fun j hj=>circularEnergy_relative_high hmK hK hξpos hk1 hj)

theorem actual_circular_energy_log_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane)(m:ℕ)(A:ℝ≥0∞)
    (hLA:circularEnergyL1 K≤A)(hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A):
    ∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤
      2*A+((8*m:ℕ):ℝ≥0∞)*A+A*(1-circularEnergyRatio)⁻¹:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [circularEnergySymbol_at_zero hZero]
  have hξpos:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  apply dyadic_middle_budget (k:=k)
  · exact fun j hj=>(circularEnergy_relative_low hK hZero hξpos hk2 hj).trans (mul_le_mul_right' hLA _)
  · exact fun j _ _=>(circularEnergy_uniform hK hξpos).trans hLA
  · intro j hj
    have hjk:k≤j:=by omega
    have he:(j-k).toNat=8*m+(j-k-((8*m:ℕ):ℤ)).toNat:=by omega
    calc
      _≤circularEnergyL2 K*circularEnergyRatio^((j-k).toNat):=circularEnergy_relative_high hmK hK hξpos hk1 hjk
      _≤((2:ℝ≥0∞)^m*A)*circularEnergyRatio^((j-k).toNat):=mul_le_mul_right' hAtom _
      _=A*circularEnergyRatio^((j-k-((8*m:ℕ):ℤ)).toNat):=by
        rw [he,pow_add,show ((2:ℝ≥0∞)^m*A)*(circularEnergyRatio^(8*m)*circularEnergyRatio^((j-k-((8*m:ℕ):ℤ)).toNat))=
          ((2:ℝ≥0∞)^m*circularEnergyRatio^(8*m))*A*circularEnergyRatio^((j-k-((8*m:ℕ):ℤ)).toNat) by ac_rfl,
          circularEnergy_ratio_cancel,one_mul]
end
end R324
