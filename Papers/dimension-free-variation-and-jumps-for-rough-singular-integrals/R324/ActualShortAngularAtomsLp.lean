import R324.ActualShortAngularScale
import R324.ActualLlogLShortEnergy
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
def shortLinearNormC (p:ℝ):ℝ≥0∞:=(shortDecayC p)^(1/p)*(8+shortRootBudget 0 (shortDecayExponent p/p))
lemma shortLinearNormC_finite {p:ℝ}(hp:1<p):shortLinearNormC p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (shortDecayC_finite hp))
    (ENNReal.add_ne_top.mpr ⟨by norm_num,shortRootBudget_finite 0 (div_pos (shortDecayExponent_pos hp) (by linarith))⟩)
lemma shortAbsoluteNormC_linear (m:ℕ)(p:ℝ):shortAbsoluteNormC m p≤
    (m+1:ℕ)*shortLinearNormC p:=by
  unfold shortAbsoluteNormC shortLinearNormC
  rw [←mul_left_comm]
  apply mul_le_mul_left'
  unfold shortRootBudget
  push_cast
  simp only [mul_zero,add_zero]
  let a:ℝ≥0∞:=(1-ENNReal.ofReal (1/2:ℝ)^(shortDecayExponent p/p))⁻¹
  let b:ℝ≥0∞:=(1-circularEnergyRatio^(shortDecayExponent p/p))⁻¹
  change a+8*(m:ℝ≥0∞)+b≤((m:ℝ≥0∞)+1)*(8+(a+b))
  rw [add_mul,mul_add,one_mul,mul_comm (m:ℝ≥0∞) 8]
  calc
    _=8*(m:ℝ≥0∞)+(a+b):=by ring
    _≤8*(m:ℝ≥0∞)+(m:ℝ≥0∞)*(a+b)+(8+(a+b)):=add_le_add (le_self_add) (le_add_self)
lemma actual_short_absolute_atom_ENNReal {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(a:ℝ≥0∞)(ha:a≠0)(hat:a≠⊤)
    (hA:circularEnergyL1 K≤a^2)(hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*a^2)(S:Finset ℤ)
    {f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    positiveMoment volume p (shortVectorRoot K S (fun _=>f))≤
      a*shortAbsoluteNormC m p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  have he:ENNReal.ofReal (a.toReal^2)=a^2:=by rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hat]
  simpa only [ENNReal.ofReal_toReal hat] using actual_short_absolute_atom_root hmK hK hZero m
    (ENNReal.toReal_pos ha hat) (by rwa [he]) (by rwa [he]) S hmf hM hp

theorem actual_lowBand_short_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    positiveMoment volume p (shortVectorRoot (angularAtom K (angularLowBand K)) S (fun _=>f))≤
      4*shortLinearNormC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let E:=angularLowBand K
  let Q:=angularAtom K E
  have hmE:=angularLowBand_measurable hmK
  have hmQ:=angularAtom_measurable hmK hmE
  have hQ:=angularAtom_integrable hK hmE
  have hz:=angularAtom_zero hK hmE
  have hμ:circleProb E≤1:=by simpa using (measure_mono (Set.subset_univ E):circleProb E≤circleProb univ)
  have hBand:∀z∈E,‖K z‖≤1:=fun z hz=>le_of_lt hz
  have ha:=angularAtom_mass_upper hK hmE (by norm_num:0≤(1:ℝ)) hBand
  simp only [ENNReal.ofReal_one,one_mul] at ha
  have hL:annularL1 Q≤2:=by
    refine (angularAtom_L1 hK hmE).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
    exact (mul_le_mul_left' (ha.trans hμ) 2).trans_eq (mul_one _)
  have hL2:circularEnergyL1 Q≤(4:ℝ≥0∞)^2:=by
    unfold circularEnergyL1
    exact (mul_le_mul_left' (pow_le_pow_left' hL 2) 4).trans_eq (by norm_num)
  have hA:circularEnergyL2 Q≤(2:ℝ≥0∞)^0*(4:ℝ≥0∞)^2:=by
    refine (angularAtom_circularL2 hK hmE (by norm_num:0≤(1:ℝ)) hBand).trans ?_
    simp only [one_pow,ENNReal.ofReal_one,mul_one]
    apply (mul_le_mul_left' hμ _).trans_eq
    norm_num
  have h:=actual_short_absolute_atom_ENNReal hmQ hQ hz 0 4 (by norm_num) (by norm_num) hL2 hA S hmf hM hp
  exact h.trans (mul_le_mul_right' (mul_le_mul_left' (by simpa using shortAbsoluteNormC_linear 0 p) _) _)

theorem actual_dyadicBand_short_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (m:ℕ)(S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    positiveMoment volume p (shortVectorRoot (angularAtom K (angularDyadicBand K m)) S (fun _=>f))≤
      32*shortLinearNormC p*(((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m+((2:ℝ≥0∞)⁻¹)^m)*
      (∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let E:=angularDyadicBand K m
  let Q:=angularAtom K E
  let a:=angularDyadicCost K m
  let d:=((2:ℝ≥0∞)⁻¹)^m
  let C:=shortLinearNormC p
  have haT:a≠⊤:=ENNReal.ofReal_ne_top
  have hd0:d≠0:=pow_ne_zero _ (by norm_num)
  have hdT:d≠⊤:=ENNReal.pow_ne_top (by norm_num)
  have hmE:=angularDyadicBand_measurable hmK m
  have hmQ:=angularAtom_measurable hmK hmE
  have hQ:=angularAtom_integrable hK hmE
  have hz:=angularAtom_zero hK hmE
  have hL:circularEnergyL1 Q≤(4*a)^2:=by
    unfold circularEnergyL1
    refine (mul_le_mul_left' (pow_le_pow_left' (dyadicBand_annularL1 hK hmK m) 2) 4).trans_eq ?_
    unfold a
    ring
  by_cases hAct:angularDyadicActive K m
  · have haP:a≠0:=by
      have hB:=dyadicBand_lower hK hmK m
      have hMass:circleProb E≠0:=ne_of_gt ((ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (by norm_num))).trans_le hAct)
      exact ne_of_gt (pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hMass) |>.trans_le hB)
    have hA:circularEnergyL2 Q≤(2:ℝ≥0∞)^(4*m+6)*(4*a)^2:=
      (active_angular_circular_ratio hmK hK m hAct).trans (mul_le_mul_left' (pow_le_pow_left' (le_mul_of_one_le_left' (by norm_num)) 2) _)
    have h:=actual_short_absolute_atom_ENNReal hmQ hQ hz (4*m+6) (4*a) (mul_ne_zero (by norm_num) haP)
      (ENNReal.mul_ne_top (by norm_num) haT) hL hA S hmf hM hp
    refine h.trans (mul_le_mul_right' ?_ _)
    calc
      _≤(4*a)*((4*m+7:ℕ)*C):=mul_le_mul_left' (by simpa only [C,show 4*m+6+1=4*m+7 by omega] using shortAbsoluteNormC_linear (4*m+6) p) _
      _=4*((4*m+7:ℕ):ℝ≥0∞)*a*C:=by ring
      _≤32*((m+1:ℕ):ℝ≥0∞)*a*C:=by
        apply mul_le_mul_right' (mul_le_mul_right' _ _) _
        push_cast
        calc
          _=16*(m:ℝ≥0∞)+28:=by ring
          _≤32*(m:ℝ≥0∞)+32:=add_le_add (mul_le_mul_right' (by norm_num) _) (by norm_num)
          _=_:=by ring
      _=32*C*(((m+1:ℕ):ℝ≥0∞)*a):=by ring
      _≤_:=mul_le_mul_left' le_self_add _
  · let b:=4*a+8*d
    have hb:b≠0:=ne_of_gt ((pos_of_ne_zero (mul_ne_zero (by norm_num) hd0)).trans_le le_add_self)
    have hbT:b≠⊤:=ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) haT,ENNReal.mul_ne_top (by norm_num) hdT⟩
    have hB:circularEnergyL1 Q≤b^2:=hL.trans (pow_le_pow_left' le_self_add 2)
    have hA:circularEnergyL2 Q≤(2:ℝ≥0∞)^0*b^2:=by
      rw [pow_zero,one_mul]
      refine (rare_angular_circular_budget hmK hK m hAct).trans ?_
      have he:64*((2:ℝ≥0∞)⁻¹)^(2*m)=(8*d)^2:=by unfold d;rw [mul_pow,←pow_mul,mul_comm 2 m];norm_num
      rw [he]
      exact pow_le_pow_left' le_add_self 2
    have h:=actual_short_absolute_atom_ENNReal hmQ hQ hz 0 b hb hbT hB hA S hmf hM hp
    refine h.trans (mul_le_mul_right' ?_ _)
    calc
      _≤b*C:=mul_le_mul_left' (by simpa [C] using shortAbsoluteNormC_linear 0 p) _
      _=(4*a+8*d)*C:=rfl
      _≤(32*(((m+1:ℕ):ℝ≥0∞)*a)+32*d)*C:=by
        apply mul_le_mul_right'
        apply add_le_add
        · calc
            _≤32*a:=mul_le_mul_right' (by norm_num) _
            _≤_:=mul_le_mul_left' (le_mul_of_one_le_left' (by simp)) _
        · exact mul_le_mul_right' (by norm_num) _
      _=_:=by ring
end
end R324
