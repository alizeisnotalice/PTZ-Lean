import R136.BVAffineStrongApprox
import R136.DyadicMeasureSelection
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2100000

def normalizationScale {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (c:BVSpace d) (r:ℝ):ℝ:=
  r*((G.mass (closedBall c r)).toReal)/(r^d)

lemma normalizationScale_pos {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (c:BVSpace d)
    {r:ℝ} (hr:0< r) (hm:0<G.mass (closedBall c r)):
    0<normalizationScale G c r :=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have ht:0<(G.mass (closedBall c r)).toReal:=ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  unfold normalizationScale
  positivity

lemma normalizationScale_coeff {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (c:BVSpace d)
    {r:ℝ} (hr:0< r) (hm:0<G.mass (closedBall c r)):
    r/(r^d*normalizationScale G c r)=((G.mass (closedBall c r)).toReal)⁻¹:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have ht:0<(G.mass (closedBall c r)).toReal:=ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  unfold normalizationScale
  field_simp [hr.ne',ht.ne']

def normalizedPolar {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0<G.mass (closedBall c r)):
    PolarGradient univ (rescaleDatum u c r (normalizationScale G c r) 0 hr.ne'):=
  rescalePolarGradient hu G c hr (normalizationScale_pos G c hr hm) 0

lemma normalizedPolar_mass {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0<G.mass (closedBall c r))
    {S:Set (BVSpace d)} (hS:MeasurableSet S):
    (normalizedPolar hu G c hr hm).mass S=G.mass ((rescaleHomeo c r hr.ne') '' S)/G.mass (closedBall c r):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  unfold normalizedPolar
  rw [rescalePolarGradient_mass hu G c hr (normalizationScale_pos G c hr hm) 0 hS,normalizationScale_coeff G c hr hm,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)),ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.div_eq_inv_mul]

lemma normalizedPolar_ball_mass_up {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0<G.mass (closedBall c r)):
    (normalizedPolar hu G c hr hm).mass (ball 0 1)  ≤  1:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [normalizedPolar_mass hu G c hr hm measurableSet_ball,rescaleHomeo_ball_image c 0 hr 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one]
  apply (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inl (measure_ne_top _ _))).mpr
  rw [one_mul]
  exact measure_mono ball_subset_closedBall

lemma normalizedPolar_ball_mass_low {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0<G.mass (closedBall c r))
    {q:ℝ≥0∞} (hDouble:q*G.mass (closedBall c r)  ≤  G.mass (closedBall c (r/4))):
    q  ≤  (normalizedPolar hu G c hr hm).mass (ball 0 (1/2)):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [normalizedPolar_mass hu G c hr hm measurableSet_ball,rescaleHomeo_ball_image c 0 hr (1/2),rescaleHomeo_apply,smul_zero,add_zero]
  have H:=hDouble.trans (measure_mono (closedBall_subset_ball (by linarith: r/4< r*(1/2))))
  exact (ENNReal.le_div_iff_mul_le (Or.inl hm.ne') (Or.inl (measure_ne_top _ _))).mpr H

lemma normalizedPolar_bad_mass {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0<G.mass (closedBall c r))
    {E:Set (BVSpace d)} (hE:MeasurableSet E):
    (normalizedPolar hu G c hr hm).mass (ball 0 1\(rescaleHomeo c r hr.ne') ⁻¹' E)  ≤ 
      G.mass (Eᶜ∩closedBall c r)/G.mass (closedBall c r):=by
  let T:=rescaleHomeo c r hr.ne'
  rw [normalizedPolar_mass hu G c hr hm (measurableSet_ball.diff (hE.preimage T.continuous.measurable))]
  apply ENNReal.div_le_div_right
  apply measure_mono
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨hy.2,?_⟩
  have H:T y∈T '' ball 0 1:=⟨y,hy.1,rfl⟩
  rw [rescaleHomeo_ball_image c 0 hr 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H
  exact ball_subset_closedBall H

lemma normalizedPolar_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c e:BVSpace d) {r:ℝ} (hr:0< r) (hm:0<G.mass (closedBall c r)):
    ENNReal.ofReal (∫ x in ball 0 1,‖(normalizedPolar hu G c hr hm).polar x-e‖ ∂(normalizedPolar hu G c hr hm).mass)  ≤ 
      (∫⁻ x in closedBall c r,ENNReal.ofReal ‖G.polar x-e‖ ∂G.mass)/G.mass (closedBall c r):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let H:=normalizedPolar hu G c hr hm
  let T:=rescaleHomeo c r hr.ne'
  let M:=G.mass (closedBall c r)
  let f:=fun x:BVSpace d=>ENNReal.ofReal ‖G.polar x-e‖
  have hi:Integrable (fun x=>‖H.polar x-e‖) (H.mass.restrict (ball 0 1)):=polar_error_integrable H e _
  change ENNReal.ofReal (∫ x in ball 0 1,‖H.polar x-e‖ ∂H.mass)  ≤  _
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _=>norm_nonneg _),←lintegral_indicator measurableSet_ball]
  change (∫⁻ x,(ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) x ∂(ENNReal.ofReal (r/(r^d*normalizationScale G c r)) • Measure.map T.symm G.mass))  ≤  _
  rw [normalizationScale_coeff G c hr hm,ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)),ENNReal.ofReal_toReal (measure_ne_top _ _),lintegral_smul_measure,smul_eq_mul]
  have hmap:(∫⁻ x,(ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) x ∂Measure.map T.symm G.mass)=
      ∫⁻ y,(ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) (T.symm y) ∂G.mass:=
    lintegral_map_equiv _ T.symm.toMeasurableEquiv
  rw [hmap,ENNReal.div_eq_inv_mul]
  apply mul_le_mul_left'
  rw [←lintegral_indicator measurableSet_closedBall]
  apply lintegral_mono
  intro y
  change (ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) (T.symm y) ≤ (closedBall c r).indicator f y
  by_cases hy:T.symm y∈ball (0:BVSpace d) 1
  · have H':y∈ball c r:=by
      have H'':y∈T '' ball 0 1:=⟨T.symm y,hy,T.apply_symm_apply y⟩
      rw [rescaleHomeo_ball_image c 0 hr 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H''
      exact H''
    rw [indicator_of_mem hy,indicator_of_mem (ball_subset_closedBall H'),T.apply_symm_apply]
  · rw [indicator_of_notMem hy]
    exact zero_le _

end
end R136
