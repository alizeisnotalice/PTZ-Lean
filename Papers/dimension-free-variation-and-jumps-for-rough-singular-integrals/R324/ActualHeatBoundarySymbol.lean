import R324.ActualLocalizedAnnularSymbol
import R324.ActualCenteredGeometricBudget
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma heatPhi_left_geometric {c:ℤ}{ξ:Plane}(hC:frequencySize c ξ<2){j:ℤ}(hj:j ≤ c):
    1-heatPhi j ξ≤2*((2:ℝ)⁻¹)^(2*dyadicDistance j c):=by
  let l:=dyadicDistance j c
  have hL:(l:ℤ)=c-j:=by rw [show l=(c-j).toNat from distance_low hj,Int.toNat_of_nonneg (by omega)]
  have hE:frequencySize j ξ=(2:ℝ)⁻¹^l*frequencySize c ξ:=by
    rw [frequencySize_from_center j c ξ,show j-c=-(l:ℤ) by omega,zpow_neg,zpow_natCast,inv_pow]
  have hU:frequencySize j ξ≤2*((2:ℝ)⁻¹)^l:=by
    rw [hE]
    exact (mul_le_mul_of_nonneg_left hC.le (by positivity)).trans_eq (mul_comm _ _)
  refine (one_sub_heatPhi_low j ξ).trans ?_
  have hh:=pow_le_pow_left₀ (frequencySize_nonneg _ _) hU 2
  calc
    _≤(2*((2:ℝ)⁻¹)^l)^2/2:=div_le_div_of_nonneg_right hh (by norm_num)
    _=_:=by rw [mul_pow,←pow_mul,mul_comm l 2];ring
lemma heatPhi_right_geometric {c:ℤ}{ξ:Plane}(hξ:0<‖ξ‖)(hC:1≤frequencySize c ξ){j:ℤ}(hj:c ≤ j):
    heatPhi j ξ≤2*((2:ℝ)⁻¹)^(2*dyadicDistance j c):=by
  let l:=dyadicDistance j c
  have hL:(l:ℤ)=j-c:=by rw [show l=(j-c).toNat from distance_high hj,Int.toNat_of_nonneg (by omega)]
  have hE:frequencySize j ξ=(2:ℝ)^l*frequencySize c ξ:=by
    rw [frequencySize_from_center j c ξ,←hL,zpow_natCast]
  have hLo:(2:ℝ)^l≤frequencySize j ξ:=by
    rw [hE]
    exact le_mul_of_one_le_right (by positivity) hC
  refine (heatPhi_high j hξ).trans ?_
  calc
    _≤2/((2:ℝ)^l)^2:=div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hLo 2)
    _=2*((2:ℝ)⁻¹)^(2*l):=by rw [←pow_mul,div_eq_mul_inv,←inv_pow,mul_comm l 2]
def localizedTotalSymbol (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(ξ:Plane):ℂ:=
  ∑j∈S,localizedAnnularSymbol K j h ξ
def localizedTailSymbol (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane):ℂ:=
  ∑j∈S.filter (fun j=>l ≤ j),localizedAnnularSymbol K j h ξ
def localizedBoundarySymbol (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane):ℂ:=
  localizedTailSymbol K S h l ξ-(heatPhi (l-h) ξ:ℂ)*localizedTotalSymbol K S h ξ

lemma localizedBoundarySymbol_bound (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane):
    ENNReal.ofReal ‖localizedBoundarySymbol K S h l ξ‖≤
      ENNReal.ofReal (1-heatPhi (l-h) ξ)*(∑j∈S.filter (fun j=>l ≤ j),ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖)+
      ENNReal.ofReal (heatPhi (l-h) ξ)*(∑j∈S.filter (fun j=>j < l),ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖):=by
  let p:=heatPhi (l-h) ξ
  let T:=localizedTailSymbol K S h l ξ
  let L:=∑j∈S.filter (fun j=>j < l),localizedAnnularSymbol K j h ξ
  have he:T+L=localizedTotalSymbol K S h ξ:=by
    unfold T L localizedTailSymbol localizedTotalSymbol
    have hEq:S.filter (fun j=>l ≤ j)=S.filter (fun j=>¬j < l):=by ext j;simp
    rw [hEq,add_comm,Finset.sum_filter_add_sum_filter_not]
  have hE:localizedBoundarySymbol K S h l ξ=((1:ℂ)-(p:ℂ))*T-(p:ℂ)*L:=by
    unfold localizedBoundarySymbol
    change T-(p:ℂ)*localizedTotalSymbol K S h ξ=_
    rw [←he]
    ring
  rw [hE]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [norm_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (heatPhi_le_one _ _)),abs_of_pos (heatPhi_pos _ _),
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr (heatPhi_le_one _ _)) (norm_nonneg _))
      (mul_nonneg (heatPhi_pos _ _).le (norm_nonneg _)),
    ENNReal.ofReal_mul (sub_nonneg.mpr (heatPhi_le_one _ _)),ENNReal.ofReal_mul (heatPhi_pos _ _).le]
  apply add_le_add
  · apply mul_le_mul_left'
    unfold T localizedTailSymbol
    exact (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq (ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _))
  · apply mul_le_mul_left'
    unfold L
    exact (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq (ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _))

theorem actual_localized_boundary_geometric (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(ξ:Plane){c:ℤ}(hξ:0<‖ξ‖)
    (hC:1≤frequencySize c ξ∧frequencySize c ξ<2)(B:ℝ≥0∞)
    (hB:∀j,ENNReal.ofReal ‖localizedAnnularSymbol K j h ξ‖≤B*halfGeom^dyadicDistance j (c+h)):
    ENNReal.ofReal ‖localizedBoundarySymbol K S h l ξ‖≤10*B*halfGeom^dyadicDistance l (c+h):=by
  refine (localizedBoundarySymbol_bound K S h l ξ).trans ?_
  apply centered_geometric_boundary _ B (c+h) l S _ _
  · exact ENNReal.ofReal_le_one.mpr (by linarith [(heatPhi_pos (l-h) ξ).le])
  · exact ENNReal.ofReal_le_one.mpr (heatPhi_le_one _ _)
  · intro hl
    have he:dyadicDistance (l-h) c=dyadicDistance l (c+h):=by unfold dyadicDistance;ring_nf
    have hh:=ENNReal.ofReal_le_ofReal (heatPhi_left_geometric hC.2 (show l-h ≤ c by omega))
    rw [he,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hh
    exact hh
  · intro hl
    have he:dyadicDistance (l-h) c=dyadicDistance l (c+h):=by unfold dyadicDistance;ring_nf
    have hh:=ENNReal.ofReal_le_ofReal (heatPhi_right_geometric hξ hC.1 (show c ≤ l-h by omega))
    rw [he,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hh
    exact hh
  · exact hB
end
end R324
