import R324.ActualCircularEnergyParsevalClass
import R324.ActualLlogLShortEnergy
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000
theorem actual_circular_spatial_energy_receiver_class {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(B:ℝ≥0∞)
    (hB:∀ξ:Plane,∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤B):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤B*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let E:ℤ→Plane→ℝ≥0∞:=fun j=>spatialCircularEnergy K ((2:ℝ)^j) f
  let W:ℤ→Plane→ℝ≥0∞:=fun j=>frequencyCircularEnergy K ((2:ℝ)^j)
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2)
  have hE:∀j,Measurable (E j):=fun j=>spatialCircularEnergy_measurable hmK hf.continuous.measurable _
  have hW:∀j,Measurable (W j):=fun j=>frequencyCircularEnergy_measurable hmK _
  have hF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  change (∫⁻x,∑j∈S,E j x)≤_
  rw [lintegral_finset_sum S (fun j _=>hE j)]
  have hEq:∀j,(∫⁻x,E j x)=∫⁻ξ,W j ξ*F ξ:=fun j=>actual_circular_energy_parseval_class hmK hK hf _
  simp_rw [hEq]
  rw [←lintegral_finset_sum S (fun j _=>(hW j).mul hF)]
  have hh:(∫⁻ξ,∑j∈S,W j ξ*F ξ)≤∫⁻ξ,B*F ξ:=by
    apply lintegral_mono
    intro ξ
    change (∑j∈S,W j ξ*F ξ)≤B*F ξ
    rw [←Finset.sum_mul]
    apply mul_le_mul_right'
    unfold W
    simp_rw [frequencyCircularEnergy_eq K hmK]
    exact hB ξ
  exact hh.trans_eq (by rw [lintegral_const_mul _ hF];unfold F;rw [←fourierFunction_parseval hf])
theorem actual_LlogL_unit_short_energy_class {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤shortUnitBudget^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  apply actual_circular_spatial_energy_receiver_class hmK hK S hf (shortUnitBudget^2)
  intro ξ
  have h:=actual_frequencyEnergyNorm_LlogL_budget hmK hK hZero S ξ
  have hB:shortModularBudget K≤shortUnitBudget:=by
    unfold shortModularBudget shortUnitBudget
    apply mul_le_mul_left'
    exact add_le_add_left (mul_le_of_le_one_right' hMod) _
  have hh:=ENNReal.rpow_le_rpow (h.trans hB) (by norm_num:0≤(2:ℝ))
  unfold frequencyEnergyNorm at hh
  rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at hh
  simp_rw [frequencyCircularEnergy_eq K hmK] at hh
  simpa only [show shortUnitBudget^(2:ℝ)=shortUnitBudget^(2:ℕ) from ENNReal.rpow_natCast shortUnitBudget 2] using hh
end
end R324
