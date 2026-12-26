import R324.ActualEuclideanAnnulusMultiplier
import R324.ActualDyadicDecaySummation
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma normalizedPlaneDirection_norm {ξ:Plane}(hξ:0<‖ξ‖):
    ‖-conj (planeComplex ξ)/(‖ξ‖:ℂ)‖=1:=by
  rw [norm_div,norm_neg,Complex.norm_conj,planeComplex_norm,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self hξ.ne']

lemma annularSymbol_at_zero {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0)(R:ℝ):actualAnnularSymbol K R 0=0:=by
  unfold actualAnnularSymbol shiftMultiplier
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  rw [annulusParamMeasure,integral_prod _ (annulusWeight_integrable hmK hK)]
  unfold annulusWeight
  simp_rw [integral_const_mul]
  rw [integral_mul_const,hZero,zero_mul]

lemma annularSymbol_low {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0){R:ℝ}(hR:0≤R){ξ:Plane}(hξ:0<‖ξ‖):
    ‖actualAnnularSymbol K R ξ‖≤(2*π*R*‖ξ‖)*(∫z,‖K z‖ ∂circleProb):=by
  rw [annularSymbol_angular_eq hmK hK R ξ hξ]
  exact (angularAnnulusMultiplier_low hK hZero _ _ (normalizedPlaneDirection_norm hξ)).trans_eq
    (by rw [abs_of_nonneg (by positivity)])

lemma annularSymbol_high {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {R:ℝ}{ξ:Plane}(hξ:0<‖ξ‖)(hR:1≤2*π*R*‖ξ‖):
    ENNReal.ofReal ‖actualAnnularSymbol K R ξ‖≤
      (∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb)^(1/2:ℝ)*
      (ENNReal.ofReal (10*(2*π*R*‖ξ‖)^(-2/3:ℝ)))^(1/2:ℝ):=by
  rw [annularSymbol_angular_eq hmK hK R ξ hξ]
  exact actual_angularAnnulusMultiplier_high hmK hR _ (normalizedPlaneDirection_norm hξ)

def annularL1 (K:Circle→ℂ):ℝ≥0∞:=ENNReal.ofReal (∫z,‖K z‖ ∂circleProb)
def annularL2 (K:Circle→ℂ):ℝ≥0∞:=
  (∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb)^(1/2:ℝ) * ENNReal.ofReal (Real.sqrt 10)
def annularHighRatio:ℝ≥0∞:=ENNReal.ofReal ((2:ℝ)^(-1/3:ℝ))

lemma annularHighRatio_lt_one:annularHighRatio<1:=by
  unfold annularHighRatio
  exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

/-- True Fourier absolute sum of arbitrarily many dyadic annuli for a
mean-zero L² angular atom. Frequency-zero treated separately. The bound
can subsequently be refined to log atom cost by using the uniform L1
bound in the middle regime. -/
theorem actual_annular_dyadic_symbol_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0)(S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤
      2*annularL1 K+annularL2 K*(1-annularHighRatio)⁻¹:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [annularSymbol_at_zero hmK hK hZero]
  have hξpos:0<‖ξ‖:=norm_pos_iff.mpr hξ
  let ρ:ℝ:=2*π*‖ξ‖
  have hρ:0<ρ:=by unfold ρ;positivity
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base ρ hρ
  apply dyadic_two_tail_sum (k:=k)
  · intro j hj
    have hL:=annularSymbol_low hmK hK hZero (R:=(2:ℝ)^j) (by positivity) hξpos
    have hNum:2*π*(2:ℝ)^j*‖ξ‖≤(2:ℝ)⁻¹^((k-j-1).toNat):=by
      let n:ℕ:=(k-j-1).toNat
      have hn:(n:ℤ)=k-j-1:=Int.toNat_of_nonneg (by omega)
      have hjk:j=k-1-(n:ℤ):=by omega
      have he:(2:ℝ)^j*ρ=(2:ℝ)^k*ρ*((2:ℝ)⁻¹^n)/2:=by
        rw [hjk,zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_one,zpow_natCast,inv_pow]
        field_simp
        <;> ring
      have hPos:0≤(2:ℝ)⁻¹^n:=by positivity
      calc
        _=(2:ℝ)^j*ρ:=by unfold ρ;ring
        _=_:=he
        _≤_:=by nlinarith only [mul_le_mul_of_nonneg_right hk2.le hPos]
    refine (ENNReal.ofReal_le_ofReal hL).trans ?_
    rw [ENNReal.ofReal_mul (by positivity),annularL1,mul_comm]
    apply mul_le_mul_left'
    have hh:=ENNReal.ofReal_le_ofReal hNum
    rwa [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hh
  · intro j hj
    let n:ℕ:=(j-k).toNat
    have hn:(n:ℤ)=j-k:=Int.toNat_of_nonneg (sub_nonneg.mpr hj)
    have hjk:j=k+(n:ℤ):=by omega
    have hF:2*π*(2:ℝ)^j*‖ξ‖≥(2:ℝ)^n:=by
      calc
        (2:ℝ)^n≤(2:ℝ)^k*ρ*(2:ℝ)^n:=le_mul_of_one_le_left (by positivity) hk1
        _=(2:ℝ)^j*ρ:=by rw [hjk,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_natCast];ring
        _=_:=by unfold ρ;ring
    have hS:1≤2*π*(2:ℝ)^j*‖ξ‖:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hF
    refine (annularSymbol_high hmK hK (R:=(2:ℝ)^j) hξpos hS).trans ?_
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
end
end R324
