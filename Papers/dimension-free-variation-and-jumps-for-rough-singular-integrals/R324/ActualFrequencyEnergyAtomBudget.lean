import R324.ActualFrequencyEnergyNorm
import R324.ActualAngularActiveRare
import R324.ActualAngularPartialSum
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def shortGeom:ℝ≥0∞:=(1-circularEnergyRatio)⁻¹
lemma shortGeom_ne_top:shortGeom≠⊤:=ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt circularEnergyRatio_lt_one))
def shortAtomConstant:ℝ≥0∞:=2000+64*shortGeom
lemma shortAtomConstant_ne_top:shortAtomConstant≠⊤:=ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) shortGeom_ne_top⟩

lemma ennsqrt_le_of_le_sq {a b:ℝ≥0∞}(h:a≤b^2):a^(1/2:ℝ)≤b:=by
  have hh:=ENNReal.rpow_le_rpow h (by norm_num:0≤(1/2:ℝ))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at hh
  norm_num at hh
  exact hh

lemma frequencyEnergyNorm_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S K ξ≤(2*circularEnergyL1 K+circularEnergyL2 K*shortGeom)^(1/2:ℝ):=by
  unfold frequencyEnergyNorm
  simp_rw [frequencyCircularEnergy_eq K hmK]
  exact ENNReal.rpow_le_rpow (actual_circular_energy_sum hmK hK hZero S ξ) (by norm_num)

lemma frequencyEnergyNorm_log_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane)(m:ℕ)(A:ℝ≥0∞)
    (hLA:circularEnergyL1 K≤A)(hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A):
    frequencyEnergyNorm S K ξ≤(2*A+((8*m:ℕ):ℝ≥0∞)*A+A*shortGeom)^(1/2:ℝ):=by
  unfold frequencyEnergyNorm
  simp_rw [frequencyCircularEnergy_eq K hmK]
  exact ENNReal.rpow_le_rpow (actual_circular_energy_log_budget hmK hK hZero S ξ m A hLA hAtom) (by norm_num)

/-- Actual square-root norm budget per centered dyadic angular atom,
uniform in frequency and finite scale set; rare band summable. -/
theorem actual_dyadicBand_frequencyEnergyNorm_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (m:ℕ)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S (angularAtom K (angularDyadicBand K m)) ξ≤
      shortAtomConstant*(((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m+((2:ℝ≥0∞)⁻¹)^m):=by
  let E:=angularDyadicBand K m
  let Q:=angularAtom K E
  let a:=angularDyadicCost K m
  let n:ℝ≥0∞:=((m+1:ℕ):ℝ≥0∞)
  let d:ℝ≥0∞:=((2:ℝ≥0∞)⁻¹)^m
  let C:=shortAtomConstant
  have hn:1≤n:=by simp [n]
  have hC:1≤C:=by unfold C shortAtomConstant;exact (by norm_num:(1:ℝ≥0∞)≤2000).trans le_self_add
  have hmE:MeasurableSet E:=angularDyadicBand_measurable hmK m
  have hmq:Measurable Q:=angularAtom_measurable hmK hmE
  have hq:Integrable Q circleProb:=angularAtom_integrable hK hmE
  have hz:∫z,Q z ∂circleProb=0:=angularAtom_zero hK hmE
  have hL:circularEnergyL1 Q≤16*a^2:=by
    unfold circularEnergyL1
    refine (mul_le_mul_left' (pow_le_pow_left' (dyadicBand_annularL1 hK hmK m) 2) 4).trans_eq ?_
    unfold a
    ring
  by_cases h:angularDyadicActive K m
  · have hA:circularEnergyL2 Q≤(2:ℝ≥0∞)^(4*m+6)*(16*a^2):=
      (active_angular_circular_ratio hmK hK m h).trans (mul_le_mul_left' (le_mul_of_one_le_left' (by norm_num)) _)
    refine (frequencyEnergyNorm_log_bound hmq hq hz S ξ (4*m+6) (16*a^2) hL hA).trans ?_
    apply ennsqrt_le_of_le_sq
    have hN:((8*(4*m+6):ℕ):ℝ≥0∞)=32*(m:ℝ≥0∞)+48:=by push_cast;ring
    rw [hN]
    have hn2:n≤n^2:=by rw [pow_two];exact le_mul_of_one_le_right' hn
    have hc1:16*(82+shortGeom)≤C:=by
      unfold C shortAtomConstant
      rw [mul_add]
      apply add_le_add
      · norm_num
      · exact mul_le_mul_right' (by norm_num:(16:ℝ≥0∞)≤64) _
    have hc2:C≤C^2:=by rw [pow_two];exact le_mul_of_one_le_right' hC
    calc
      _=16*(50+32*(m:ℝ≥0∞)+shortGeom)*a^2:=by ring
      _≤16*((82+shortGeom)*n)*a^2:=by
        apply mul_le_mul_right'
        apply mul_le_mul_left'
        unfold n
        push_cast
        rw [mul_add,mul_one,add_mul]
        calc
          _=32*(m:ℝ≥0∞)+(50+shortGeom):=by ring
          _≤82*(m:ℝ≥0∞)+(82+shortGeom):=add_le_add (mul_le_mul_right' (by norm_num) _) (add_le_add_right (by norm_num) _)
          _≤_:=add_le_add_right le_self_add _
      _=(16*(82+shortGeom))*n*a^2:=by ring
      _≤C^2*n^2*a^2:=mul_le_mul_right' (mul_le_mul' (hc1.trans hc2) hn2) _
      _=(C*(n*a))^2:=by ring
      _≤(C*(n*a+d))^2:=pow_le_pow_left' (mul_le_mul_left' le_self_add _) 2
  · have hA:circularEnergyL2 Q≤64*d^2:=by
      have hh:=rare_angular_circular_budget hmK hK m h
      rw [two_mul m,pow_add,←pow_two] at hh
      exact hh
    refine (frequencyEnergyNorm_bound hmq hq hz S ξ).trans (ENNReal.rpow_le_rpow (add_le_add (mul_le_mul_left' hL 2) (mul_le_mul_right' hA shortGeom)) (by norm_num:0≤(1/2:ℝ))) |>.trans ?_
    apply ennsqrt_le_of_le_sq
    have hC1:32≤C^2:= (show (32:ℝ≥0∞)≤C by unfold C shortAtomConstant;exact (by norm_num:(32:ℝ≥0∞)≤2000).trans le_self_add).trans (by rw [pow_two];exact le_mul_of_one_le_right' hC)
    have hC2:64*shortGeom≤C^2:= (show (64:ℝ≥0∞)*shortGeom≤C by unfold C shortAtomConstant;exact le_add_self).trans
      (by rw [pow_two];exact le_mul_of_one_le_right' hC)
    calc
      _=32*a^2+(64*shortGeom)*d^2:=by ring
      _≤C^2*a^2+C^2*d^2:=add_le_add (mul_le_mul_right' hC1 _) (mul_le_mul_right' hC2 _)
      _=(C*a)^2+(C*d)^2:=by ring
      _≤(C*a+C*d)^2:=by
        rw [add_sq]
        calc
          _≤(C*a)^2+(C*d)^2+2*(C*a)*(C*d):=le_self_add
          _=_:=by ring
      _=(C*(a+d))^2:=by ring
      _≤(C*(n*a+d))^2:=pow_le_pow_left' (mul_le_mul_left' (add_le_add_right (le_mul_of_one_le_left' hn) _) _) 2
end
end R324
