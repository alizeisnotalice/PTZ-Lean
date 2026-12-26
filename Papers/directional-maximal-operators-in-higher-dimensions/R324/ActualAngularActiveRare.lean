import R324.ActualAngularAtomCosts
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1600000

theorem active_angular_annular_ratio {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(m:ℕ)
    (hA:angularDyadicActive K m):
    annularL2 (angularAtom K (angularDyadicBand K m))≤(2:ℝ≥0∞)^(4*m+4)*angularDyadicCost K m:=by
  let μ:=circleProb (angularDyadicBand K m)
  let a:=angularDyadicCost K m
  have hμ:μ≤1:=by simpa [μ] using (measure_mono (Set.subset_univ (angularDyadicBand K m)):circleProb (angularDyadicBand K m)≤circleProb univ)
  have hS:μ^(1/2:ℝ)≤1:=by
    simpa using ENNReal.rpow_le_rpow hμ (by norm_num:0≤(1/2:ℝ))
  have hD:1≤(2:ℝ≥0∞)^(4*m)*μ:=by
    have hh:=mul_le_mul_left' hA ((2:ℝ≥0∞)^(4*m))
    rwa [ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)] at hh
  have hB:(2:ℝ≥0∞)^m*μ≤a:=dyadicBand_lower hK hmK m
  calc
    _≤8*(2:ℝ≥0∞)^(m+1)*μ^(1/2:ℝ):=dyadicBand_annularL2 hK hmK m
    _≤8*(2:ℝ≥0∞)^(m+1)*((2:ℝ≥0∞)^(4*m)*μ):=mul_le_mul_left' (hS.trans hD) _
    _=(2:ℝ≥0∞)^(4*m+4)*((2:ℝ≥0∞)^m*μ):=by
      rw [pow_add,pow_add]
      have he:(2:ℝ≥0∞)^4=16:=by norm_num
      rw [he,pow_one]
      calc
        _=(8*2)*((2:ℝ≥0∞)^(4*m))*((2:ℝ≥0∞)^m)*μ:=by ac_rfl
        _=_:=by norm_num;ac_rfl
    _≤_:=mul_le_mul_left' hB _

theorem rare_angular_annular_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(m:ℕ)
    (hA:¬angularDyadicActive K m):
    annularL2 (angularAtom K (angularDyadicBand K m))≤16*((2:ℝ≥0∞)⁻¹)^m:=by
  let μ:=circleProb (angularDyadicBand K m)
  have hμ:μ≤((2:ℝ≥0∞)^(4*m))⁻¹:=(lt_of_not_ge hA).le
  have hS:=ENNReal.rpow_le_rpow hμ (by norm_num:0≤(1/2:ℝ))
  have hI:(((2:ℝ≥0∞)^(4*m))⁻¹)^(1/2:ℝ)=((2:ℝ≥0∞)^(2*m))⁻¹:=by
    rw [ENNReal.inv_rpow,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,←ENNReal.rpow_natCast]
    congr 2
    push_cast
    ring
  rw [hI] at hS
  calc
    _≤8*(2:ℝ≥0∞)^(m+1)*μ^(1/2:ℝ):=dyadicBand_annularL2 hK hmK m
    _≤8*(2:ℝ≥0∞)^(m+1)*((2:ℝ≥0∞)^(2*m))⁻¹:=mul_le_mul_left' hS _
    _=16*((2:ℝ≥0∞)⁻¹)^m:=by
      rw [two_mul m,pow_add,pow_add]
      rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by positivity))]
      simp only [pow_one]
      have he:(2:ℝ≥0∞)^m*((2:ℝ≥0∞)^m)⁻¹=1:=
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      calc
        _=(8*2)*((2:ℝ≥0∞)^m*((2:ℝ≥0∞)^m)⁻¹)*((2:ℝ≥0∞)^m)⁻¹:=by ac_rfl
        _=_:=by rw [he,mul_one,ENNReal.inv_pow];norm_num

theorem active_angular_circular_ratio {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(m:ℕ)
    (hA:angularDyadicActive K m):
    circularEnergyL2 (angularAtom K (angularDyadicBand K m))≤(2:ℝ≥0∞)^(4*m+6)*(angularDyadicCost K m)^2:=by
  let μ:=circleProb (angularDyadicBand K m)
  let a:=angularDyadicCost K m
  have hD:1≤(2:ℝ≥0∞)^(4*m)*μ:=by
    have hh:=mul_le_mul_left' hA ((2:ℝ≥0∞)^(4*m))
    rwa [ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)] at hh
  have hU:μ≤(2:ℝ≥0∞)^(4*m)*μ^2:=by
    have hh:=mul_le_mul_right' hD μ
    rwa [one_mul,mul_assoc,←pow_two] at hh
  have hB:((2:ℝ≥0∞)^m*μ)^2≤a^2:=pow_le_pow_left' (dyadicBand_lower hK hmK m) 2
  calc
    _≤16*((2:ℝ≥0∞)^(m+1))^2*μ:=dyadicBand_circularL2 hK hmK m
    _≤16*((2:ℝ≥0∞)^(m+1))^2*((2:ℝ≥0∞)^(4*m)*μ^2):=mul_le_mul_left' hU _
    _=(2:ℝ≥0∞)^(4*m+6)*((2:ℝ≥0∞)^m*μ)^2:=by
      rw [pow_add,pow_add,pow_one,mul_pow,mul_pow]
      rw [show (2:ℝ≥0∞)^6=64 by norm_num,show (2:ℝ≥0∞)^2=4 by norm_num]
      calc
        _=(16*4)*((2:ℝ≥0∞)^m)^2*((2:ℝ≥0∞)^(4*m))*μ^2:=by ring
        _=_:=by rw [show (16:ℝ≥0∞)*4=64 by norm_num];ring
    _≤_:=mul_le_mul_left' hB _

theorem rare_angular_circular_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(m:ℕ)
    (hA:¬angularDyadicActive K m):
    circularEnergyL2 (angularAtom K (angularDyadicBand K m))≤64*((2:ℝ≥0∞)⁻¹)^(2*m):=by
  let μ:=circleProb (angularDyadicBand K m)
  have hμ:μ≤((2:ℝ≥0∞)^(4*m))⁻¹:=(lt_of_not_ge hA).le
  calc
    _≤16*((2:ℝ≥0∞)^(m+1))^2*μ:=dyadicBand_circularL2 hK hmK m
    _≤16*((2:ℝ≥0∞)^(m+1))^2*((2:ℝ≥0∞)^(4*m))⁻¹:=mul_le_mul_left' hμ _
    _=64*((2:ℝ≥0∞)⁻¹)^(2*m):=by
      rw [show 4*m=2*m+2*m by omega,pow_add (2:ℝ≥0∞),pow_one,mul_pow,←pow_mul,pow_add,ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by positivity))]
      have he:(2:ℝ≥0∞)^(2*m)*((2:ℝ≥0∞)^(2*m))⁻¹=1:=
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      calc
        _=(16*2^2)*((2:ℝ≥0∞)^(2*m)*((2:ℝ≥0∞)^(2*m))⁻¹)*((2:ℝ≥0∞)^(2*m))⁻¹:=by ac_rfl
        _=_:=by rw [he,mul_one,ENNReal.inv_pow];norm_num
end
end R324
