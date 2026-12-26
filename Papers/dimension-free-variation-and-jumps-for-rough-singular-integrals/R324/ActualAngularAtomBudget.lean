import R324.ActualAngularActiveRare
import R324.ActualAngularPartialSum
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def annularGeom :ℝ≥0∞:=(1-annularHighRatio)⁻¹
lemma annularGeom_ne_top:annularGeom≠⊤:=ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt annularHighRatio_lt_one))

/-- True low-band and logarithmic (large active or rare) atom bounds in
a single uniform finite dyadic annular Fourier receiver. -/
theorem actual_dyadicBand_symbol_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (m:ℕ)(S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol (angularAtom K (angularDyadicBand K m)) ((2:ℝ)^j) ξ‖≤
      (28+2*annularGeom)*((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m+16*annularGeom*((2:ℝ≥0∞)⁻¹)^m:=by
  let E:=angularDyadicBand K m
  let Q:=angularAtom K E
  let a:=angularDyadicCost K m
  have hmE:MeasurableSet E:=angularDyadicBand_measurable hmK m
  have hmq:Measurable Q:=angularAtom_measurable hmK hmE
  have hq:Integrable Q circleProb:=angularAtom_integrable hK hmE
  have hz:∫z,Q z ∂circleProb=0:=angularAtom_zero hK hmE
  have hL:annularL1 Q≤2*a:=dyadicBand_annularL1 hK hmK m
  by_cases h:angularDyadicActive K m
  · have hA:annularL2 Q≤(2:ℝ≥0∞)^(4*m+4)*(2*a):=
      (active_angular_annular_ratio hmK hK m h).trans (mul_le_mul_left' (le_mul_of_one_le_left' (by norm_num)) _)
    refine (actual_annular_atom_log_budget_of_le hmq hq hz S ξ (4*m+4) (2*a) hL hA).trans ?_
    refine le_trans ?_ le_self_add
    have hE:((3*(4*m+4):ℕ):ℝ≥0∞)=12*((m:ℕ):ℝ≥0∞)+12:=by push_cast;ring
    rw [hE]
    change 2*(2*a)+(12*(m:ℝ≥0∞)+12)*(2*a)+(2*a)*annularGeom≤_
    push_cast
    have h1:annularGeom≤annularGeom*((m:ℝ≥0∞)+1):=le_mul_of_one_le_right' (by simp)
    calc
      _=(24*(m:ℝ≥0∞)+28)*a+2*annularGeom*a:=by ring
      _≤(28*((m:ℝ≥0∞)+1))*a+2*annularGeom*((m:ℝ≥0∞)+1)*a:=by
        apply add_le_add
        · apply mul_le_mul_right'
          rw [mul_add,mul_one]
          exact add_le_add_right (mul_le_mul_right' (by norm_num: (24:ℝ≥0∞)≤28) _) _
        · rw [mul_assoc 2 annularGeom,←mul_assoc 2 annularGeom]
          exact mul_le_mul_right' (by rw [mul_assoc];exact mul_le_mul_left' h1 _) _
      _=_:=by ring
  · have hA:annularL2 Q≤16*((2:ℝ≥0∞)⁻¹)^m:=rare_angular_annular_budget hmK hK m h
    refine (actual_annular_dyadic_symbol_sum hmq hq hz S ξ).trans ?_
    have hh:=add_le_add (mul_le_mul_left' hL 2) (mul_le_mul_right' hA annularGeom)
    refine hh.trans ?_
    rw [show 2*(2*a)=4*a by ring,show 16*((2:ℝ≥0∞)⁻¹)^m*annularGeom=16*annularGeom*((2:ℝ≥0∞)⁻¹)^m by ring]
    apply add_le_add_right
    apply mul_le_mul_right'
    calc
      (4:ℝ≥0∞)≤28:=by norm_num
      _≤28+2*annularGeom:=le_self_add
      _≤_:=le_mul_of_one_le_right' (by push_cast;simp)
theorem actual_lowBand_symbol_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol (angularAtom K (angularLowBand K)) ((2:ℝ)^j) ξ‖≤4+8*annularGeom:=by
  let E:=angularLowBand K
  let Q:=angularAtom K E
  have hmE:MeasurableSet E:=angularLowBand_measurable hmK
  have hmq:Measurable Q:=angularAtom_measurable hmK hmE
  have hq:Integrable Q circleProb:=angularAtom_integrable hK hmE
  have hz:∫z,Q z ∂circleProb=0:=angularAtom_zero hK hmE
  have hμ:circleProb E≤1:=by simpa using (measure_mono (Set.subset_univ E):circleProb E≤circleProb univ)
  have hM:∀z∈E,‖K z‖≤1:=fun z hz=>le_of_lt hz
  have ha:=angularAtom_mass_upper hK hmE (by norm_num:0≤(1:ℝ)) hM
  simp only [ENNReal.ofReal_one,one_mul] at ha
  have hL:annularL1 Q≤2:=by
    refine (angularAtom_L1 hK hmE).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
    exact (mul_le_mul_left' (ha.trans hμ) 2).trans_eq (mul_one _)
  have hA:annularL2 Q≤8:=by
    refine (angularAtom_annularL2 hK hmE (by norm_num:0≤(1:ℝ)) hM).trans ?_
    rw [ENNReal.ofReal_one,mul_one]
    exact (mul_le_mul_left' (by simpa using ENNReal.rpow_le_rpow hμ (by norm_num:0≤(1/2:ℝ))) 8).trans_eq (mul_one _)
  exact (actual_annular_dyadic_symbol_sum hmq hq hz S ξ).trans (by
    have hh:=add_le_add (mul_le_mul_left' hL 2) (mul_le_mul_right' hA annularGeom)
    exact hh.trans_eq (by norm_num))
end
end R324
