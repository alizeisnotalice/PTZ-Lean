import R324.ActualLlogLAnnularSymbol
import R324.ActualFiniteAnnuliAtom
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2100000
def annularUnitBudget:ℝ≥0∞:=
  4+40*annularGeom+(28+2*annularGeom)*ENNReal.ofReal (1+(Real.log 2)⁻¹)
lemma annularUnitBudget_finite:annularUnitBudget≠⊤:=by
  unfold annularUnitBudget
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) annularGeom_ne_top⟩,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) annularGeom_ne_top⟩) ENNReal.ofReal_ne_top⟩

theorem actual_LlogL_unit_finite_annuli_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ):
    (∫x,‖dyadicAnnuliSum S K (f:Plane→ℂ) x‖^2)≤annularUnitBudget.toReal^2*(∫x,‖f x‖^2):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  apply actual_finite_annuli_L2_of_symbol_budget hmK hK S f annularUnitBudget annularUnitBudget_finite
  intro ξ
  refine (actual_LlogL_annular_symbol_sum hmK hK hZero S ξ).trans ?_
  unfold annularModularBudget annularUnitBudget
  apply add_le_add_left
  exact mul_le_of_le_one_right' hMod

lemma dyadicAnnulusOperator_smul {K:Circle→ℂ}(a:ℂ)(j:ℤ)(f:Plane→ℂ)(x:Plane):
    dyadicAnnulusOperator (fun z=>a*K z) j f x=a*dyadicAnnulusOperator K j f x:=by
  unfold dyadicAnnulusOperator shiftConvolution annulusWeight
  rw [←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro p;ring
lemma dyadicAnnuliSum_smul (K:Circle→ℂ)(a:ℂ)(S:Finset ℤ)(f:Plane→ℂ)(x:Plane):
    dyadicAnnuliSum S (fun z=>a*K z) f x=a*dyadicAnnuliSum S K f x:=by
  unfold dyadicAnnuliSum
  simp_rw [dyadicAnnulusOperator_smul]
  rw [Finset.mul_sum]

/-- Actual uniform planar L² bounds for arbitrary finite dyadic annular
sums and a genuine arbitrary measurable angular LlogL kernel.  This is
a strong-type preparatory result, not the long-jump endpoint. -/
theorem actual_LlogL_finite_annuli_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0){A:ℝ}(hA:0<A)(hMod:orliczModular circleProb K A≤1)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ):
    (∫x,‖dyadicAnnuliSum S K (f:Plane→ℂ) x‖^2)≤(A*annularUnitBudget.toReal)^2*(∫x,‖f x‖^2):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK hA (hMod.trans_lt ENNReal.one_lt_top)
  let L:Circle→ℂ:=fun z=>(A:ℂ)⁻¹*K z
  have hmL:Measurable L:=measurable_const.mul hmK
  have hL0:∫z,L z ∂circleProb=0:=by unfold L;rw [integral_const_mul,hZero,mul_zero]
  have hLM:orliczModular circleProb L 1=orliczModular circleProb K A:=by
    unfold orliczModular L
    apply lintegral_congr
    intro z
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,div_one,mul_comm,←div_eq_mul_inv]
  have hh:=actual_LlogL_unit_finite_annuli_L2 hmL hL0 (hLM.trans_le hMod) S f
  have he:K=fun z=>(A:ℂ)*L z:=by
    funext z
    unfold L
    have ha:(A:ℂ)≠0:=by exact_mod_cast hA.ne'
    rw [←mul_assoc,mul_inv_cancel₀ ha,one_mul]
  rw [he]
  simp_rw [dyadicAnnuliSum_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,mul_pow,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg A)).trans_eq (by ring)
end
end R324
