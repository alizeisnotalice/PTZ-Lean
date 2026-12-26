import R324.ActualShortAbsVectorLp
import R324.ActualShortOffsetGeometry
import R324.ActualCenteredGeometricBudget
namespace R324
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform
noncomputable section
set_option maxHeartbeats 3000000

theorem actual_short_offset_symbol_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:circularEnergyL1 K≤A)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)*ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)≤
      512*A*shortOffsetFactor m h:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [circularEnergySymbol_at_zero hZero]
  have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  have hC:1≤frequencySize k ξ∧frequencySize k ξ<2:=⟨hk1,hk2⟩
  let E:=fun j:ℤ=>ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)
  have hU:∀j,E j≤A:=fun _=>(circularEnergy_uniform hK hξp).trans hLA
  have hL:∀j,j<k→E j≤A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat):=
    fun j hj=>(circularEnergy_relative_low hK hZero hξp hk2 hj).trans (mul_le_mul_right' hLA _)
  have hR:∀j,k≤j→E j≤((2:ℝ≥0∞)^m*A)*circularEnergyRatio^((j-k).toNat):=
    fun j hj=>(circularEnergy_relative_high hmK hK hξp hk1 hj).trans (mul_le_mul_right' hAtom _)
  have hPt:∀j,E j*ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)≤128*A*shortOffsetFactor m h*halfGeom^dyadicDistance j (k+h):=by
    intro j
    let d:=dyadicDistance j (k+h)
    have hd:dyadicDistance (j-h) k=d:=by unfold d dyadicDistance;congr 1;ring
    have hE:=short_dyadic_envelope_transport E A m k h j hU hL hR
    have hD:ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)≤64*halfGeom^(4*d):=by
      have hB:=pow_le_pow_left₀ (heatPhiDiff_nonneg _ _) (heatPhiDiff_geometric hξp hC (j-h)) 2
      rw [hd,mul_pow,←pow_mul,show (2*d)*2=4*d by omega] at hB
      refine (ENNReal.ofReal_le_ofReal hB).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)⁻¹),
        ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat]
      norm_num [halfGeom]
    refine (mul_le_mul' hE hD).trans ?_
    change 2*A*shortOffsetFactor m h*(2:ℝ≥0∞)^d*(64*halfGeom^(4*d))≤128*A*shortOffsetFactor m h*halfGeom^d
    have he:(2:ℝ≥0∞)^d*halfGeom^(4*d)=(halfGeom^d)^3:=by
      unfold halfGeom
      rw [show 4*d=d+3*d by omega,pow_add,←mul_assoc,←mul_pow,show (2:ℝ≥0∞)*2⁻¹=1 from ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,one_mul,←pow_mul,mul_comm 3 d]
    calc
      _=128*A*shortOffsetFactor m h*((2:ℝ≥0∞)^d*halfGeom^(4*d)):=by ring
      _≤_:=by
        rw [he,←pow_mul]
        exact mul_le_mul_left' (halfGeom_pow_le (by omega)) _
  exact (centered_geometric_sum _ (128*A*shortOffsetFactor m h) _ S hPt).trans_eq (by ring)

theorem actual_short_offset_L2_class {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:circularEnergyL1 K≤A)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤
      1024*A*shortOffsetFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let E:=fun j x=>spatialCircularEnergy K ((2:ℝ)^j) (heatDifference (j-h) f) x
  let F:=fun ξ=>ENNReal.ofReal (‖𝓕 f ξ‖^2)
  let W:=fun j ξ=>frequencyCircularEnergy K ((2:ℝ)^j) ξ*ENNReal.ofReal ((heatPhiDiff (j-h) ξ)^2)
  have hmE:∀j,Measurable (E j):=fun j=>spatialCircularEnergy_measurable hmK (hf.heatDifference _).continuous.measurable _
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  have hmW:∀j,Measurable (W j):=by
    intro j
    have hM:Measurable (heatPhiDiff (j-h)):=by unfold heatPhiDiff heatPhi frequencySize;fun_prop
    exact (frequencyCircularEnergy_measurable hmK _).mul ((hM.pow_const (2:ℕ)).ennreal_ofReal)
  have hEq:∀j,(∫⁻x,E j x)=∫⁻ξ,W j ξ*F ξ:=by
    intro j
    unfold E
    rw [actual_circular_energy_parseval_class hmK hK (hf.heatDifference _) _]
    apply lintegral_congr
    intro ξ
    rw [actual_heatDifference_fourier _ hf,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatPhiDiff_nonneg _ _),
      mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    unfold W F
    ring
  have hPt:∀x,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤2*∑j∈S,E j x:=by
    intro x
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _=>shortAbsAmplitude_sq_le_energy hmK _ (hf.heatDifference _).continuous.measurable x
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun j _=>hmE j)),lintegral_finset_sum _ (fun j _=>hmE j)]
  simp_rw [hEq]
  rw [←lintegral_finset_sum _ (fun j _=>(hmW j).mul hmF)]
  have hB:∀ξ,(∑j∈S,W j ξ*F ξ)≤(512*A*shortOffsetFactor m h)*F ξ:=by
    intro ξ
    rw [←Finset.sum_mul]
    apply mul_le_mul_right'
    unfold W
    simp_rw [frequencyCircularEnergy_eq K hmK]
    exact actual_short_offset_symbol_sum hmK hK hZero m A hLA hAtom S h ξ
  refine (mul_le_mul_left' (lintegral_mono hB) _).trans_eq ?_
  rw [lintegral_const_mul _ hmF,←fourierFunction_parseval hf]
  ring
end
end R324
