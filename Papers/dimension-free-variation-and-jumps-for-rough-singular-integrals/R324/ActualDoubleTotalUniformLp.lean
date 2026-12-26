import R324.ActualDoubleFactorTotalLp
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
def doubleTotalNormC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  (∑k∈Finset.range 29,(doubleHeatCoeff k:ℝ≥0∞))*
    ((heatSqC (p/(p-1)))^(p/(p/(p-1)))*positiveAnnularVectorC K p*heatSqC p)^(1/p)
lemma doubleTotalSingle_boundedData {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ)(k:ℕ){f:Plane→ℂ}(hf:BoundedData volume f):
    BoundedData volume (doubleTotalSingle K S h k f):=
  BoundedData.sum_plane S _ (fun j=>(((hf.heatSmallPair k (j-h)).annulus hmK hK ((2:ℝ)^j)).heatSmallPair 0 (j-h)))
theorem actual_doubleTotal_uniform_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,ENNReal.ofReal (‖doubleLocalizedTotal K S h f x‖^p))≤
      (doubleTotalNormC K p)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let C:=((heatSqC (p/(p-1)))^(p/(p/(p-1)))*positiveAnnularVectorC K p*heatSqC p)^(1/p)
  let J:ℝ≥0∞:=(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p)
  let F:=fun k x=>ENNReal.ofReal ‖doubleTotalSingle K S h k f x‖
  let G:=fun k x=>(doubleHeatCoeff k:ℝ≥0∞)*F k x
  have hmF:∀k,Measurable (F k):=fun k=>(doubleTotalSingle_boundedData hmK hK S h k hf).1.norm.ennreal_ofReal
  have hmG:∀k,Measurable (G k):=fun k=>measurable_const.mul (hmF k)
  have hPt:∀x,ENNReal.ofReal ‖doubleLocalizedTotal K S h f x‖≤∑k∈Finset.range 29,G k x:=by
    intro x
    rw [actual_doubleLocalizedTotal_eq hmK hK S h hf]
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq ?_
    simp_rw [norm_mul,ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)),ENNReal.ofReal_mul (norm_nonneg _)]
    apply Finset.sum_congr rfl
    intro k hk
    unfold G F
    norm_num
  have hSum:positiveMoment volume p (fun x=>ENNReal.ofReal ‖doubleLocalizedTotal K S h f x‖)≤
      ∑k∈Finset.range 29,positiveMoment volume p (G k):=
    (positiveMoment_mono volume (by linarith) hPt).trans (positiveMoment_finset_sum volume (by linarith) _ G hmG)
  have hB:∀k,positiveMoment volume p (G k)≤(doubleHeatCoeff k:ℝ≥0∞)*C*J:=by
    intro k
    unfold G
    rw [positiveMoment_mul_const volume (by linarith:0<p) _ (hmF k),min_eq_left hp.le,ENNReal.rpow_one]
    have hh:=actual_doubleTotalSingle_Lp hmK hK S h k hf hp
    have hP:=ENNReal.rpow_le_rpow hh (by positivity:0≤1/p)
    unfold positiveMoment F
    rw [if_pos hp.le]
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤p)]
    refine (mul_le_mul_left' hP _).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    unfold C J
    ring
  have hNorm:=hSum.trans (Finset.sum_le_sum (fun k _=>hB k))
  rw [←Finset.sum_mul,←Finset.sum_mul] at hNorm
  unfold positiveMoment at hNorm
  rw [if_pos hp.le] at hNorm
  have hp' :=ENNReal.rpow_le_rpow hNorm (by linarith:0≤p)
  rw [←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hp'
  unfold J at hp'
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,
    show (1/p)*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hp'
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤p)] at hp'
  exact hp'
end
end R324
