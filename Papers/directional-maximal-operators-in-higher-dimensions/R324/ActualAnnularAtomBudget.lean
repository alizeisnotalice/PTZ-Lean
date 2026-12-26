import R324.ActualAnnularSymbolEstimates
import R324.ActualDyadicMiddleBudget
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2300000

lemma annularSymbol_uniform {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {R:ℝ}{ξ:Plane}(hξ:0<‖ξ‖):
    ENNReal.ofReal ‖actualAnnularSymbol K R ξ‖≤annularL1 K:=by
  rw [annularSymbol_angular_eq hmK hK R ξ hξ]
  unfold annularL1 angularAnnulusMultiplier
  apply ENNReal.ofReal_le_ofReal
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (angularAnnulusMultiplier_integrable hK _ _).norm hK.norm
  intro z
  change ‖K z*radialOscillation _‖≤‖K z‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (radialOscillation_uniform _)

lemma annularSymbol_relative_low {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0){ξ:Plane}(hξ:0<‖ξ‖){k j:ℤ}
    (hk:((2:ℝ)^k)*(2*π*‖ξ‖)<2)(hj:j<k):
    ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤annularL1 K*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat):=by
  have hL:=annularSymbol_low hmK hK hZero (R:=(2:ℝ)^j) (by positivity) hξ
  let ρ:ℝ:=2*π*‖ξ‖
  let n:ℕ:=(k-j-1).toNat
  have hn:(n:ℤ)=k-j-1:=Int.toNat_of_nonneg (by omega)
  have hjk:j=k-1-(n:ℤ):=by omega
  have he:(2:ℝ)^j*ρ=(2:ℝ)^k*ρ*((2:ℝ)⁻¹^n)/2:=by
    rw [hjk,zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_one,zpow_natCast,inv_pow]
    field_simp
    <;> ring
  have hPos:0≤(2:ℝ)⁻¹^n:=by positivity
  have hk':((2:ℝ)^k)*ρ<2:=hk
  have hNum:2*π*(2:ℝ)^j*‖ξ‖≤(2:ℝ)⁻¹^n:=by
    calc
      _=(2:ℝ)^j*ρ:=by unfold ρ;ring
      _=_:=he
      _≤_:=by nlinarith only [mul_le_mul_of_nonneg_right hk'.le hPos]
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  rw [ENNReal.ofReal_mul (by positivity),annularL1,mul_comm]
  apply mul_le_mul_left'
  have hh:=ENNReal.ofReal_le_ofReal hNum
  rwa [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hh

lemma annularSymbol_relative_high {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {ξ:Plane}(hξ:0<‖ξ‖){k j:ℤ}
    (hk:1≤((2:ℝ)^k)*(2*π*‖ξ‖))(hj:k≤j):
    ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤annularL2 K*annularHighRatio^((j-k).toNat):=by
  let ρ:ℝ:=2*π*‖ξ‖
  let n:ℕ:=(j-k).toNat
  have hn:(n:ℤ)=j-k:=Int.toNat_of_nonneg (sub_nonneg.mpr hj)
  have hjk:j=k+(n:ℤ):=by omega
  have hF:2*π*(2:ℝ)^j*‖ξ‖≥(2:ℝ)^n:=by
    calc
      (2:ℝ)^n≤(2:ℝ)^k*ρ*(2:ℝ)^n:=le_mul_of_one_le_left (by positivity) hk
      _=(2:ℝ)^j*ρ:=by rw [hjk,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_natCast];ring
      _=_:=by unfold ρ;ring
  have hS:1≤2*π*(2:ℝ)^j*‖ξ‖:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hF
  refine (annularSymbol_high hmK hK (R:=(2:ℝ)^j) hξ hS).trans ?_
  have he:(10*(2*π*(2:ℝ)^j*‖ξ‖)^(-2/3:ℝ))^(1/2:ℝ)≤Real.sqrt 10*((2:ℝ)^(-1/3:ℝ))^n:=by
    rw [Real.mul_rpow (by norm_num:0≤(10:ℝ)) (by positivity),Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh:=Real.rpow_le_rpow_of_nonpos (by positivity:0<(2:ℝ)^n) hF (by norm_num: -2/3*(1/2:ℝ)≤0)
    rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)) n, mul_comm (n:ℝ),Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_natCast] at hh
    norm_num at hh ⊢
    exact hh
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  unfold annularL2 annularHighRatio
  have hP:ENNReal.ofReal (Real.sqrt 10)*ENNReal.ofReal ((2:ℝ)^(-1/3:ℝ))^n=
      ENNReal.ofReal (Real.sqrt 10*((2:ℝ)^(-1/3:ℝ))^n):=by
    rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hh:ENNReal.ofReal ((10*(2*π*(2:ℝ)^j*‖ξ‖)^(-2/3:ℝ))^(1/2:ℝ))≤
      ENNReal.ofReal (Real.sqrt 10)*ENNReal.ofReal ((2:ℝ)^(-1/3:ℝ))^n:=
    (ENNReal.ofReal_le_ofReal he).trans_eq hP.symm
  exact (mul_le_mul_left' hh _).trans_eq (mul_assoc _ _ _).symm

lemma annular_ratio_cancel (m:ℕ):
    (2:ℝ≥0∞)^m*annularHighRatio^(3*m)=1:=by
  unfold annularHighRatio
  rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_pow (by norm_num),←ENNReal.ofReal_mul (by positivity)]
  have he:((2:ℝ)^(-1/3:ℝ))^(3*m)=(2:ℝ)^(-(m:ℝ)):=by
    rw [←Real.rpow_natCast ((2:ℝ)^(-1/3:ℝ)) (3*m),←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    congr 1
    push_cast
    ring
  rw [he,Real.rpow_neg (by norm_num:0≤(2:ℝ)),Real.rpow_natCast,mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one]

/-- Actual logarithmic in angular atom L2/L1 ratio dyadic annular sum.
No angular normalization/level-density premise except the explicit atom
cost ratio. This is the correct key logarithmic LlogL summability gate. -/
theorem actual_annular_atom_log_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0)(S:Finset ℤ)(ξ:Plane)(m:ℕ)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*annularL1 K):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤
      2*annularL1 K+((3*m:ℕ):ℝ≥0∞)*annularL1 K+annularL1 K*(1-annularHighRatio)⁻¹:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [annularSymbol_at_zero hmK hK hZero]
  have hξpos:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  apply dyadic_middle_budget (k:=k)
  · exact fun j hj=>annularSymbol_relative_low hmK hK hZero hξpos hk2 hj
  · exact fun j _ _=>annularSymbol_uniform hmK hK hξpos
  · intro j hj
    have hjk:k≤j:=by omega
    have he:(j-k).toNat=3*m+(j-k-((3*m:ℕ):ℤ)).toNat:=by omega
    calc
      _≤annularL2 K*annularHighRatio^((j-k).toNat):=annularSymbol_relative_high hmK hK hξpos hk1 hjk
      _≤((2:ℝ≥0∞)^m*annularL1 K)*annularHighRatio^((j-k).toNat):=mul_le_mul_right' hAtom _
      _=annularL1 K*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat):=by
        rw [he,pow_add,show ((2:ℝ≥0∞)^m*annularL1 K)*(annularHighRatio^(3*m)*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat))=
          ((2:ℝ≥0∞)^m*annularHighRatio^(3*m))*annularL1 K*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat) by ac_rfl,
          annular_ratio_cancel,one_mul]
end
end R324
