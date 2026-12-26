import R324.ActualOffsetLocalization
import R324.ActualAnnularAtomCost
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def localizedAnnularSymbol (K:Circle→ℂ)(j h:ℤ)(ξ:Plane):ℂ:=
  actualAnnularSymbol K ((2:ℝ)^j) ξ*(heatPhiDiff (j-h) ξ:ℂ)

theorem actual_localized_annular_symbol_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A){ξ:Plane}(hξ:0<‖ξ‖){k:ℤ}
    (hC:1≤frequencySize k ξ∧frequencySize k ξ<2)(j h:ℤ):
    ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖≤16*A*offsetFactor m h*((2:ℝ≥0∞)⁻¹)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hEnv:=dyadic_envelope_transport (fun j=>ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖) A m k h j
    (fun j=>(annularSymbol_uniform hmK hK hξ).trans hLA)
    (fun j hj=>(annularSymbol_relative_low hmK hK hZero hξ hC.2 hj).trans (mul_le_mul_right' hLA _))
    (fun j hj=>(annularSymbol_relative_high hmK hK hξ hC.1 hj).trans (mul_le_mul_right' hAtom _))
  have hD:dyadicDistance (j-h) k=d:=by unfold d dyadicDistance;ring_nf
  have hDiff:=ENNReal.ofReal_le_ofReal (heatPhiDiff_geometric hξ hC (j-h))
  rw [hD,ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hDiff
  unfold localizedAnnularSymbol
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatPhiDiff_nonneg _ _),ENNReal.ofReal_mul (norm_nonneg _)]
  refine (mul_le_mul' hEnv hDiff).trans_eq ?_
  rw [two_mul d,pow_add,←ENNReal.inv_pow]
  have hCancel:(2:ℝ≥0∞)^d*((2:ℝ≥0∞)^d)⁻¹=1:=
    ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  calc
    _=16*A*offsetFactor m h*((2:ℝ≥0∞)^d*((2:ℝ≥0∞)^d)⁻¹)*((2:ℝ≥0∞)^d)⁻¹:=by ring
    _=_:=by rw [hCancel,mul_one,ENNReal.inv_pow]

lemma localizedAnnularSymbol_zero {K:Circle→ℂ}(j h:ℤ):localizedAnnularSymbol K j h 0=0:=by
  unfold localizedAnnularSymbol heatPhiDiff heatPhi frequencySize
  simp
end
end R324
