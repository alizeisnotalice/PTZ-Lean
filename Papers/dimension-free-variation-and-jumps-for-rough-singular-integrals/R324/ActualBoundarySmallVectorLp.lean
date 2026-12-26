import R324.ActualBoundaryDifferenceGeometry
import R324.ActualPositiveHeatVectorLp
namespace R324
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
variable {N:ℕ}
def boundarySmallVectorC (p:ℝ):ℝ≥0∞:=2*4^(p/2)*2^(p/2)*12^p*positiveHeatVectorC p
theorem actual_boundarySmallPair_vector_Lp (l:Time N→ℤ)(hl:Monotone l)(k:ℤ)
    (f:Time N→Plane→ℂ)(hf:∀i,BoundedData volume (f i)){M p:ℝ}(hM:∀i x,‖f i x‖≤M)(hp:1<p):
    (∫⁻x,(vectorSq (fun i=>boundarySmallPair (l i+k) (l i) (f i)) x)^(p/2))≤
      boundarySmallVectorC p*(boundaryGeom k)^p*(∫⁻x,(vectorSq f x)^(p/2)):=by
  let j:=fun i:Time N=>l i+k
  let A:=fun i=>boundaryHeatA k (j i)
  let B:=fun i=>boundaryHeatB k (j i)
  have hj:Monotone j:=fun i i' hi=>add_le_add_right (hl hi) _
  have hA:Monotone A:=(boundaryHeatA_mono k).comp hj
  have hB:Monotone B:=(boundaryHeatB_mono k).comp hj
  let g:=fun i x=>ENNReal.ofReal ‖f i x‖
  have hmg:∀i,Measurable (g i):=fun i=>(hf i).1.norm.ennreal_ofReal
  let G:=fun i=>positiveHeat (A i) (g i)
  let H:=fun i=>positiveHeat (B i) (g i)
  have hmG:∀i,Measurable (G i):=fun i=>positiveHeat_measurable _ (hmg i)
  have hmH:∀i,Measurable (H i):=fun i=>positiveHeat_measurable _ (hmg i)
  let c:=12*boundaryGeom k
  have hc:∀i x,ENNReal.ofReal ‖boundarySmallPair (j i) (l i) (f i) x‖≤c*(G i x+H i x):=by
    intro i x
    have h:=actual_boundarySmallPair_majorant (j i) (l i) (hf i) x
    have e:j i-l i=k:=by unfold j;ring
    rw [e] at h
    exact h
  have hSq:∀x,vectorSq (fun i=>boundarySmallPair (j i) (l i) (f i)) x≤
      (4*c^2)*(vectorPosSq G x+vectorPosSq H x):=by
    intro x
    unfold vectorSq vectorPosSq
    rw [mul_add,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    refine (pow_le_pow_left' (hc i x) 2).trans ?_
    rw [mul_pow]
    have h1:(G i x+H i x)^2≤4*((G i x)^2+(H i x)^2):=by
      have hh:=ennreal_rpow_add_coarse (G i x) (H i x) (show 0≤(2:ℝ) by norm_num)
      simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using (show (G i x+H i x)^((2:ℝ))≤4*((G i x)^((2:ℝ))+(H i x)^((2:ℝ))) by simpa only [show (2:ℝ≥0∞)^(2:ℝ)=4 by rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast];norm_num] using hh)
    exact (mul_le_mul_left' h1 _).trans_eq (by ring)
  have hPt:∀x,(vectorSq (fun i=>boundarySmallPair (j i) (l i) (f i)) x)^(p/2)≤
      (4*c^2)^(p/2)*2^(p/2)*((vectorPosSq G x)^(p/2)+(vectorPosSq H x)^(p/2)):=by
    intro x
    refine (ENNReal.rpow_le_rpow (hSq x) (by positivity:p/2≥0)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact (mul_le_mul_left' (ennreal_rpow_add_coarse _ _ (by positivity:p/2≥0)) _).trans_eq (by ring)
  have hGA:=actual_positive_heat_vector_all_p A hA g hmg (fun i x=>ENNReal.ofReal_le_ofReal (hM i x)) ENNReal.ofReal_ne_top hp
  have hHA:=actual_positive_heat_vector_all_p B hB g hmg (fun i x=>ENNReal.ofReal_le_ofReal (hM i x)) ENNReal.ofReal_ne_top hp
  have he:∀x,vectorPosSq g x=vectorSq f x:=by
    intro x
    unfold vectorPosSq vectorSq g
    simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [he] at hGA hHA
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ ((vectorPosSq_measurable hmG).pow_const _ |>.add ((vectorPosSq_measurable hmH).pow_const _)),
    lintegral_add_left ((vectorPosSq_measurable hmG).pow_const _)]
  refine (mul_le_mul_left' (add_le_add hGA hHA) _).trans_eq ?_
  unfold boundarySmallVectorC c
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:p/2≥0),←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
    show (2:ℕ)*(p/2)=p by push_cast;ring,ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
  ring
end
end R324
