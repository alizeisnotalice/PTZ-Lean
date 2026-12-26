import R324.ActualAngularAtom
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1800000

lemma angularAtom_annularL2 {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)
    {M:ℝ}(hM:0≤M)(hBand:∀z∈E,‖K z‖≤M):
    annularL2 (angularAtom K E)≤8*ENNReal.ofReal M*(circleProb E)^(1/2:ℝ):=by
  unfold annularL2
  have h:=ENNReal.rpow_le_rpow (angularAtom_square hK hmE hM hBand) (by norm_num:0≤(1/2:ℝ))
  refine (mul_le_mul_right' h _).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have h4:(4:ℝ≥0∞)^(1/2:ℝ)=2:=by
    have he:ENNReal.ofReal ((4:ℝ)^(1/2:ℝ))=(ENNReal.ofReal 4)^(1/2:ℝ):=
      (ENNReal.ofReal_rpow_of_nonneg (x:=4) (p:=1/2) (by norm_num) (by norm_num)).symm
    rw [←ENNReal.ofReal_ofNat (n:=4),←he,←Real.sqrt_eq_rpow]
    norm_num
  have hP:(ENNReal.ofReal (M^2))^(1/2:ℝ)=ENNReal.ofReal M:=by
    rw [ENNReal.ofReal_pow hM,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num
  rw [h4,hP]
  calc
    _=(2*ENNReal.ofReal (Real.sqrt 10))*ENNReal.ofReal M*(circleProb E)^(1/2:ℝ):=by ac_rfl
    _≤_:=by
      apply mul_le_mul_right'
      apply mul_le_mul_right'
      rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
      have hR:2*Real.sqrt 10≤8:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(10:ℝ)),Real.sqrt_nonneg 10]
      exact (ENNReal.ofReal_le_ofReal hR).trans_eq (by norm_num)

lemma angularAtom_circularL2 {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)
    {M:ℝ}(hM:0≤M)(hBand:∀z∈E,‖K z‖≤M):
    circularEnergyL2 (angularAtom K E)≤16*ENNReal.ofReal (M^2)*circleProb E:=by
  unfold circularEnergyL2
  refine (mul_le_mul_right' (angularAtom_square hK hmE hM hBand) _).trans ?_
  calc
    _=(4*ENNReal.ofReal (Real.sqrt 12))*ENNReal.ofReal (M^2)*circleProb E:=by ac_rfl
    _≤_:=by
      apply mul_le_mul_right'
      apply mul_le_mul_right'
      rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
      have hR:4*Real.sqrt 12≤16:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(12:ℝ)),Real.sqrt_nonneg 12]
      exact (ENNReal.ofReal_le_ofReal hR).trans_eq (by norm_num)

def angularDyadicBand (K:Circle→ℂ)(m:ℕ):Set Circle:={z| (2:ℝ)^m≤‖K z‖∧‖K z‖<(2:ℝ)^(m+1)}
lemma angularDyadicBand_measurable {K:Circle→ℂ}(hmK:Measurable K)(m:ℕ):MeasurableSet (angularDyadicBand K m):=
  (measurableSet_le measurable_const hmK.norm).inter (measurableSet_lt hmK.norm measurable_const)
def angularDyadicCost (K:Circle→ℂ)(m:ℕ):ℝ≥0∞:=ENNReal.ofReal (angularAtomMass K (angularDyadicBand K m))
def angularDyadicActive (K:Circle→ℂ)(m:ℕ):Prop:=((2:ℝ≥0∞)^(4*m))⁻¹≤circleProb (angularDyadicBand K m)

lemma dyadicBand_lower {K:Circle→ℂ}(hK:Integrable K circleProb)(hmK:Measurable K)(m:ℕ):
    (2:ℝ≥0∞)^m*circleProb (angularDyadicBand K m)≤angularDyadicCost K m:=by
  have h:=angularAtom_mass_lower hK (angularDyadicBand_measurable hmK m) (m:=(2:ℝ)^m) (by positivity) (fun z hz=>hz.1)
  rw [ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at h
  exact h

lemma dyadicBand_annularL1 {K:Circle→ℂ}(hK:Integrable K circleProb)(hmK:Measurable K)(m:ℕ):
    annularL1 (angularAtom K (angularDyadicBand K m))≤2*angularDyadicCost K m:=by
  have h:=angularAtom_L1 hK (angularDyadicBand_measurable hmK m)
  rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at h
  exact h

lemma dyadicBand_annularL2 {K:Circle→ℂ}(hK:Integrable K circleProb)(hmK:Measurable K)(m:ℕ):
    annularL2 (angularAtom K (angularDyadicBand K m))≤8*(2:ℝ≥0∞)^(m+1)*(circleProb (angularDyadicBand K m))^(1/2:ℝ):=by
  have h:=angularAtom_annularL2 hK (angularDyadicBand_measurable hmK m) (M:=(2:ℝ)^(m+1)) (by positivity) (fun z hz=>hz.2.le)
  rw [ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at h
  exact h

lemma dyadicBand_circularL2 {K:Circle→ℂ}(hK:Integrable K circleProb)(hmK:Measurable K)(m:ℕ):
    circularEnergyL2 (angularAtom K (angularDyadicBand K m))≤16*((2:ℝ≥0∞)^(m+1))^2*circleProb (angularDyadicBand K m):=by
  have h:=angularAtom_circularL2 hK (angularDyadicBand_measurable hmK m) (M:=(2:ℝ)^(m+1)) (by positivity) (fun z hz=>hz.2.le)
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at h
  exact h
end
end R324
