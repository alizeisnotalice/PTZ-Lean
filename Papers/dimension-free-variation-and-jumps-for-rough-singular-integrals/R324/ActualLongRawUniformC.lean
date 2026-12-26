import R324.ActualDoubleLongRawMVJ
import R324.ActualShortOffsetDecayLp
namespace R324
open MeasureTheory Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
def unitReferenceKernel:Circle→ℂ:=fun _=>1
lemma angularMass_reference:angularMass unitReferenceKernel=1:=by
  unfold angularMass unitReferenceKernel
  simp
lemma positiveAnnularVectorC_reference_le {K:Circle→ℂ}(hK:Integrable K circleProb)(hLA:annularL1 K≤1){p:ℝ}(hp:1<p):
    positiveAnnularVectorC K p≤positiveAnnularVectorC unitReferenceKernel p:=by
  have hW:angularMass K≤angularMass unitReferenceKernel:=by rw [angularMass_reference,angularMass_eq_annularL1 hK];exact hLA
  have hW2:(angularMass K)^2≤(angularMass unitReferenceKernel)^2:=pow_le_pow_left' hW 2
  unfold positiveAnnularVectorC
  split_ifs
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    unfold vectorAnnularHighC
    exact mul_le_mul_right' (mul_le_mul_right' hW2 _) _
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    unfold vectorAnnularHighC
    exact mul_le_mul_right' (mul_le_mul_right' hW2 _) _
  · exact hW2
lemma positiveAnnularVectorC_reference_finite {p:ℝ}(hp:1<p):
    positiveAnnularVectorC unitReferenceKernel p≠⊤:=by
  unfold positiveAnnularVectorC
  split_ifs with h h'
  · apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    unfold vectorAnnularHighC
    rw [angularMass_reference]
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg ?_ ENNReal.ofReal_ne_top)
    exact one_div_nonneg.mpr (div_nonneg (by positivity) (by linarith))
  · apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    unfold vectorAnnularHighC
    rw [angularMass_reference]
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg ?_ ENNReal.ofReal_ne_top)
    have hq:1<p/(p-1)/2:=by
      rw [lt_div_iff₀ (by norm_num:0<(2:ℝ)),lt_div_iff₀ (by linarith:0<p-1)]
      linarith
    exact one_div_nonneg.mpr (div_nonneg (by linarith) (by linarith))
  · rw [angularMass_reference];norm_num
lemma positiveHeatVectorC_finite {p:ℝ}(hp:1<p):positiveHeatVectorC p≠⊤:=by
  unfold positiveHeatVectorC
  split_ifs with h h'
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  · apply ENNReal.rpow_ne_top_of_nonneg _ ENNReal.ofReal_ne_top
    have hq:1<p/(p-1)/2:=by
      rw [lt_div_iff₀ (by norm_num:0<(2:ℝ)),lt_div_iff₀ (by linarith:0<p-1)]
      linarith
    exact mul_nonneg (by linarith) (by linarith)
  · norm_num
lemma boundarySmallVectorC_finite {p:ℝ}(hp:1<p):boundarySmallVectorC p≠⊤:=by
  unfold boundarySmallVectorC
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))) (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))) (positiveHeatVectorC_finite hp)
lemma doubleTotalNormC_reference_le {K:Circle→ℂ}(hK:Integrable K circleProb)(hLA:annularL1 K≤1){p:ℝ}(hp:1<p):
    doubleTotalNormC K p≤doubleTotalNormC unitReferenceKernel p:=by
  unfold doubleTotalNormC
  exact mul_le_mul_left' (ENNReal.rpow_le_rpow
    (mul_le_mul_right' (mul_le_mul_left' (positiveAnnularVectorC_reference_le hK hLA hp) _) _) (by positivity)) _
lemma doubleTotalNormC_reference_finite {p:ℝ}(hp:1<p):doubleTotalNormC unitReferenceKernel p≠⊤:=by
  unfold doubleTotalNormC
  have hs:1<p/(p-1):=by rw [lt_div_iff₀ (by linarith:0<p-1)];linarith
  exact ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _=>ENNReal.natCast_ne_top _)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (heatSqC_finite hs))
      (positiveAnnularVectorC_reference_finite hp)) (heatSqC_finite hp)))
lemma doubleBoundaryNormC_reference_le {K:Circle→ℂ}(hK:Integrable K circleProb)(hLA:annularL1 K≤1){p:ℝ}(hp:1<p):
    doubleBoundaryNormC K p≤doubleBoundaryNormC unitReferenceKernel p:=by
  unfold doubleBoundaryNormC boundaryComponentNormC
  gcongr
  exact positiveAnnularVectorC_reference_le hK hLA hp
lemma doubleBoundaryNormC_reference_finite {p:ℝ}(hp:1<p):doubleBoundaryNormC unitReferenceKernel p≠⊤:=by
  unfold doubleBoundaryNormC boundaryComponentNormC
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _=>ENNReal.natCast_ne_top _) (by norm_num))
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (boundarySmallVectorC_finite hp))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (positiveAnnularVectorC_reference_finite hp) (heatSqC_finite hp))))
def longRawC (kind:Fin 3)(p q:ℝ)(K:Circle→ℂ):ℝ≥0∞:=
  if kind=0 then doubleLongRawMaxC K p else if kind=1 then doubleLongRawVarC K p q else doubleLongRawJumpC K p
lemma longRawC_reference_le (kind:Fin 3){K:Circle→ℂ}(hK:Integrable K circleProb)(hLA:annularL1 K≤1){p q:ℝ}(hp:1<p):
    longRawC kind p q K≤longRawC kind p q unitReferenceKernel:=by
  have hT:=doubleTotalNormC_reference_le hK hLA hp
  have hB:=doubleBoundaryNormC_reference_le hK hLA hp
  unfold longRawC
  split_ifs
  · unfold doubleLongRawMaxC;gcongr
  · unfold doubleLongRawVarC;gcongr
  · unfold doubleLongRawJumpC;gcongr
lemma longRawC_reference_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):
    longRawC kind p q unitReferenceKernel≠⊤:=by
  have hT:=ENNReal.rpow_ne_top_of_nonneg (by linarith:0≤p) (doubleTotalNormC_reference_finite hp)
  have hB:=ENNReal.rpow_ne_top_of_nonneg (by linarith:0≤p) (doubleBoundaryNormC_reference_finite hp)
  have h2:∀x:ℝ,0≤x→(2:ℝ≥0∞)^x≠⊤:=fun x hx=>ENNReal.rpow_ne_top_of_nonneg hx (by norm_num)
  have h4:∀x:ℝ,0≤x→(4:ℝ≥0∞)^x≠⊤:=fun x hx=>ENNReal.rpow_ne_top_of_nonneg hx (by norm_num)
  unfold longRawC
  split_ifs
  · unfold doubleLongRawMaxC
    exact ENNReal.mul_ne_top (h2 _ (by positivity)) (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)) ENNReal.ofReal_ne_top) hT,hB⟩)
  · unfold doubleLongRawVarC
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (h4 _ (by positivity)) (h2 _ (by positivity)))
      (ENNReal.add_ne_top.mpr ⟨?_,ENNReal.mul_ne_top (h4 _ (by positivity)) hB⟩)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (h2 _ (by positivity)) (h2 _ (by positivity)))) (heatVarLpC_ne_top hp hq)) hT
  · unfold doubleLongRawJumpC
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (h4 _ (by positivity)) (h2 _ (by positivity)))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (heatJumpUnnormalizedC_finite hp) hT,ENNReal.mul_ne_top (h4 _ (by positivity)) hB⟩)
end
end R324
