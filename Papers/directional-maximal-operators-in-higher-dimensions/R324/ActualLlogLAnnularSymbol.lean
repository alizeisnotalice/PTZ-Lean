import R324.ActualAngularAtomBudget
import R324.ActualAngularSymbolLinearity
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def annularModularBudget (K:Circle→ℂ):ℝ≥0∞:=
  4+40*annularGeom+(28+2*annularGeom)*ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1

lemma annularModularBudget_finite {K:Circle→ℂ}(hK:orliczModular circleProb K 1<⊤):annularModularBudget K≠⊤:=by
  unfold annularModularBudget
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) annularGeom_ne_top⟩,?_⟩
  apply ENNReal.mul_ne_top _ hK.ne
  apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
  exact ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) annularGeom_ne_top⟩

theorem actual_annular_cutoff_symbol_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (N:ℕ)(S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ‖≤annularModularBudget K:=by
  let L:=angularAtom K (angularLowBand K)
  let Q:ℕ→Circle→ℂ:=fun m=>angularAtom K (angularDyadicBand K m)
  let f:ℤ→ℝ≥0∞:=fun j=>ENNReal.ofReal ‖actualAnnularSymbol L ((2:ℝ)^j) ξ‖
  let g:ℕ→ℤ→ℝ≥0∞:=fun m j=>ENNReal.ofReal ‖actualAnnularSymbol (Q m) ((2:ℝ)^j) ξ‖
  have hPoint:∀j:ℤ,ENNReal.ofReal ‖actualAnnularSymbol (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ‖≤f j+∑m∈Finset.range N,g m j:=by
    intro j
    rw [actualAnnularSymbol_sum_cutoff hmK hK N]
    refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    apply add_le_add_left
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  refine (Finset.sum_le_sum (fun j _=>hPoint j)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  have hL:∑j∈S,f j≤4+8*annularGeom:=actual_lowBand_symbol_budget hmK hK S ξ
  have hg:∀m:ℕ,∑j∈S,g m j≤(28+2*annularGeom)*((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m+16*annularGeom*((2:ℝ≥0∞)⁻¹)^m:=
    fun m=>actual_dyadicBand_symbol_budget hmK hK m S ξ
  have hG:=Finset.sum_le_sum (s:=Finset.range N) (fun m _=>hg m)
  rw [Finset.sum_add_distrib] at hG
  have hG1:∑m∈Finset.range N,(28+2*annularGeom)*((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m≤
      (28+2*annularGeom)*(ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1):=by
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum]
    exact mul_le_mul_left' (angularDyadic_modular_sum hmK hK (Finset.range N)) _
  have hG2:∑m∈Finset.range N,16*annularGeom*((2:ℝ≥0∞)⁻¹)^m≤32*annularGeom:=by
    rw [←Finset.mul_sum]
    have hGeo:∑m∈Finset.range N,((2:ℝ≥0∞)⁻¹)^m≤2:=by
      refine (ENNReal.sum_le_tsum (Finset.range N)).trans_eq ?_
      rw [ENNReal.tsum_geometric]
      norm_num
    exact (mul_le_mul_left' hGeo _).trans_eq (by ring)
  exact (add_le_add hL (hG.trans (add_le_add hG1 hG2))).trans_eq (by unfold annularModularBudget;ring)

/-- Actual finite dyadic Fourier absolute sum for an arbitrary mean-zero
angular LlogL kernel, no finite-layer assumption. -/
theorem actual_LlogL_annular_symbol_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤annularModularBudget K:=by
  let F:ℕ→ℝ≥0∞:=fun N=>∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ‖
  have hT:Tendsto F atTop (𝓝 (∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖)):=by
    apply tendsto_finset_sum
    intro j hj
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((actualAnnularSymbol_cutoff_tendsto hmK hK hZero ((2:ℝ)^j) ξ).norm)
  exact le_of_tendsto hT (Eventually.of_forall fun N=>actual_annular_cutoff_symbol_sum hmK hK N S ξ)
end
end R324
