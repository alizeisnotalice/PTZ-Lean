import R324.ActualProjectedPhaseEnergy
import R324.ActualCircularShift
import R324.ActualDyadicFrequencyBounds
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def circularEnergySymbol (K:Circle→ℂ)(R:ℝ)(ξ:Plane):ℝ:=∫t in Ioc (1:ℝ) 2,t⁻¹*‖circularSymbol K (R*t) ξ‖^2
lemma circularEnergySymbol_at_zero {K:Circle→ℂ}(hZero:∫z,K z ∂circleProb=0)(R:ℝ):circularEnergySymbol K R 0=0:=by
  unfold circularEnergySymbol
  simp [circularSymbol_at_zero,hZero]
lemma circularEnergySymbol_phase_eq (K:Circle→ℂ)(R:ℝ)(ξ:Plane)(hξ:0<‖ξ‖):
    circularEnergySymbol K R ξ=phaseEnergy K (2*π*R*‖ξ‖) (-conj (planeComplex ξ)/(‖ξ‖:ℂ)):=by
  unfold circularEnergySymbol phaseEnergy
  simp_rw [circularSymbol_phase_eq K R _ ξ hξ]
def circularEnergyL1 (K:Circle→ℂ):ℝ≥0∞:=4*(annularL1 K)^2
def circularEnergyL2 (K:Circle→ℂ):ℝ≥0∞:=(∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb)*ENNReal.ofReal (Real.sqrt 12)
def circularEnergyRatio:ℝ≥0∞:=ENNReal.ofReal ((2:ℝ)^(-1/8:ℝ))
lemma circularEnergyRatio_lt_one:circularEnergyRatio<1:=by
  unfold circularEnergyRatio
  exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

lemma circularEnergy_relative_low {K:Circle→ℂ}(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0){ξ:Plane}(hξ:0<‖ξ‖){k j:ℤ}
    (hk:((2:ℝ)^k)*(2*π*‖ξ‖)<2)(hj:j<k):
    ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤circularEnergyL1 K*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat):=by
  rw [circularEnergySymbol_phase_eq _ _ _ hξ]
  let s:ℝ:=2*π*(2:ℝ)^j*‖ξ‖
  have hs:0<s:=by unfold s;positivity
  have hS:s≤(2:ℝ)⁻¹^((k-j-1).toNat):=by
    unfold s
    rw [show 2*π*(2:ℝ)^j*‖ξ‖=(2:ℝ)^j*(2*π*‖ξ‖) by ring]
    exact relativeFrequency_low (by positivity) hk hj
  have hS1:s≤1:=hS.trans (pow_le_one₀ (by positivity) (by norm_num))
  have hC:=phaseEnergy_low hK hZero s _ (normalizedPlaneDirection_norm hξ)
  rw [abs_of_pos hs] at hC
  refine (ENNReal.ofReal_le_ofReal hC).trans ?_
  have hA:0≤∫z,‖K z‖ ∂circleProb:=integral_nonneg fun _=>norm_nonneg _
  have hE:(2*s*(∫z,‖K z‖ ∂circleProb))^2≤4*(∫z,‖K z‖ ∂circleProb)^2*(2:ℝ)⁻¹^((k-j-1).toNat):=by
    have hh:s^2≤(2:ℝ)⁻¹^((k-j-1).toNat):=(by nlinarith only [mul_le_mul_of_nonneg_left hS1 hs.le,hS])
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤4*(∫z,‖K z‖ ∂circleProb)^2 by positivity)]
  refine (ENNReal.ofReal_le_ofReal hE).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow hA,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat]
  rfl

lemma circularEnergy_relative_high {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {ξ:Plane}(hξ:0<‖ξ‖){k j:ℤ}(hk:1≤((2:ℝ)^k)*(2*π*‖ξ‖))(hj:k≤j):
    ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤circularEnergyL2 K*circularEnergyRatio^((j-k).toNat):=by
  rw [circularEnergySymbol_phase_eq _ _ _ hξ]
  let s:ℝ:=2*π*(2:ℝ)^j*‖ξ‖
  let n:ℕ:=(j-k).toNat
  have hs:0<s:=by unfold s;positivity
  have hF:(2:ℝ)^n≤s:=by
    unfold s n
    rw [show 2*π*(2:ℝ)^j*‖ξ‖=(2:ℝ)^j*(2*π*‖ξ‖) by ring]
    exact relativeFrequency_high hk hj
  have hS:1≤s:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hF
  refine (phaseEnergy_high hmK hK hS _ (normalizedPlaneDirection_norm hξ)).trans ?_
  have he:(12*s^(-1/4:ℝ))^(1/2:ℝ)≤Real.sqrt 12*((2:ℝ)^(-1/8:ℝ))^n:=by
    rw [Real.mul_rpow (by norm_num:0≤(12:ℝ)) (by positivity),Real.sqrt_eq_rpow,←Real.rpow_mul hs.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh:=Real.rpow_le_rpow_of_nonpos (by positivity:0<(2:ℝ)^n) hF (by norm_num: -1/4*(1/2:ℝ)≤0)
    rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)) n,mul_comm (n:ℝ),Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_natCast] at hh
    norm_num at hh ⊢
    exact hh
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  unfold circularEnergyL2 circularEnergyRatio
  have hh:ENNReal.ofReal ((12*s^(-1/4:ℝ))^(1/2:ℝ))≤ENNReal.ofReal (Real.sqrt 12)*ENNReal.ofReal ((2:ℝ)^(-1/8:ℝ))^n:=by
    rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal he
  exact (mul_le_mul_left' hh _).trans_eq (mul_assoc _ _ _).symm
end
end R324
