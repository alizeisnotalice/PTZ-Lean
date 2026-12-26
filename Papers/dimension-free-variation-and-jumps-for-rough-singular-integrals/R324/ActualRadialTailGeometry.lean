import R324.ActualLlogLShortVariation
import R324.ActualAnnularTailJumpAtom
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators Interval
noncomputable section
set_option maxHeartbeats 2200000

lemma actual_radial_integrand_integrableOn {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane){u v:ℝ}(hu:0<u):
    IntegrableOn (fun r:ℝ=>(r:ℂ)⁻¹*circularConvolution K r f x) (Set.Ioc u v) volume:=by
  have hN:0≤M:=(norm_nonneg (f x)).trans (hM x)
  have hMe:Measurable (fun r:ℝ=>circularConvolution K r f x):=
    (circularConvolution_joint_measurable hmK hmf).comp (measurable_id.prodMk measurable_const)
  have hB:∀r,‖circularConvolution K r f x‖≤M*(∫z,‖K z‖ ∂circleProb):=fun r=>
    shiftConvolution_bound circleProb K (circularShift r) f hK (circularShift_measurable r) hmf hM x
  apply (integrableOn_const (C:=u⁻¹*(M*(∫z,‖K z‖ ∂circleProb))) measure_Ioc_lt_top.ne).mono'
    ((Complex.continuous_ofReal.measurable.inv.mul hMe).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans hr.1)]
  exact mul_le_mul (inv_anti₀ hu hr.1.le) (hB r) (norm_nonneg _) (inv_nonneg.mpr hu.le)

lemma actual_radial_annulus_add {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane){u v w:ℝ}(hu:0<u)(huv:u≤v)(hvw:v≤w):
    euclideanPlaneAnnulus K f u v x+euclideanPlaneAnnulus K f v w x=euclideanPlaneAnnulus K f u w x:=by
  let a:ℝ→ℂ:=fun r=>(r:ℂ)⁻¹*circularConvolution K r f x
  have h1:IntervalIntegrable a volume u v:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact actual_radial_integrand_integrableOn hmK hK hmf hM x hu
  have h2:IntervalIntegrable a volume v w:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hvw]
    exact actual_radial_integrand_integrableOn hmK hK hmf hM x (hu.trans_le huv)
  have h:=intervalIntegral.integral_add_adjacent_intervals h1 h2
  simpa [euclideanPlaneAnnulus,weightedRadialIntegral,a,intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_of_le hvw,intervalIntegral.integral_of_le (huv.trans hvw)] using h
lemma euclideanPlaneAnnulus_self (K:Circle→ℂ)(f:Plane→ℂ)(u:ℝ)(x:Plane):euclideanPlaneAnnulus K f u u x=0:=by
  simp [euclideanPlaneAnnulus,weightedRadialIntegral]

lemma actual_dyadic_annulus_eq {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(j:ℤ)(x:Plane):
    dyadicAnnulusOperator K j f x=euclideanPlaneAnnulus K f ((2:ℝ)^j) ((2:ℝ)^(j+1)) x:=by
  let R:ℝ:=(2:ℝ)^j
  have hR:0<R:=by unfold R;positivity
  have hf:Measurable (fun p:Circle×ℝ=>f (x-annulusShift R p)):=
    hmf.comp (measurable_const.sub (annulusShift_measurable _))
  have hi:Integrable (fun p:Circle×ℝ=>annulusWeight K p*f (x-annulusShift R p)) annulusParamMeasure:=by
    simpa only [mul_comm] using (annulusWeight_integrable hmK hK).bdd_mul hf.aestronglyMeasurable ⟨M,fun p=>hM _⟩
  unfold dyadicAnnulusOperator shiftConvolution
  change (∫p,annulusWeight K p*f (x-annulusShift R p) ∂annulusParamMeasure)=_
  rw [annulusParamMeasure,integral_prod_symm _ hi]
  have he:∀t:ℝ,(∫z,annulusWeight K (z,t)*f (x-annulusShift R (z,t)) ∂circleProb)=
      (t:ℂ)⁻¹*circularConvolution K (R*t) f x:=by
    intro t
    unfold circularConvolution shiftConvolution
    rw [←integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall _)
    intro z
    change K z*(t:ℂ)⁻¹*f (x-(R*t)•euclideanCircle z)=(t:ℂ)⁻¹*(K z*f (x-(R*t)•euclideanCircle z))
    ring
  simp_rw [he]
  change weightedRadialIntegral (fun t=>circularConvolution K (R*t) f x) 1 2=_
  rw [weightedRadialIntegral_scale (fun r=>circularConvolution K r f x) hR (show (1:ℝ)≤2 by norm_num),mul_one]
  unfold R euclideanPlaneAnnulus
  rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]

lemma dyadicFloor_exists {t:ℝ}(ht:0<t):∃k:ℤ,(2:ℝ)^k≤t∧t<(2:ℝ)^(k+1):=by
  obtain ⟨k,h1,h2⟩:=dyadicFrequency_base t ht
  refine ⟨-k,?_,?_⟩
  · rw [zpow_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    simpa [mul_comm] using h1
  · rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_neg,zpow_one,inv_mul_eq_div,lt_div_iff₀ (by positivity)]
    simpa [mul_comm] using h2
def dyadicFloor (t:ℝ):ℤ:=if ht:0<t then Classical.choose (dyadicFloor_exists ht) else 0
lemma dyadicFloor_bounds {t:ℝ}(ht:0<t):
    (2:ℝ)^(dyadicFloor t)≤t∧t<(2:ℝ)^(dyadicFloor t+1):=by
  unfold dyadicFloor
  rw [dif_pos ht]
  exact Classical.choose_spec (dyadicFloor_exists ht)
lemma dyadicFloor_mono {s t:ℝ}(hs:0<s)(hst:s≤t):dyadicFloor s≤dyadicFloor t:=by
  by_contra h
  have hu:dyadicFloor t+1≤dyadicFloor s:=by omega
  have he:(2:ℝ)^(dyadicFloor t+1)≤(2:ℝ)^(dyadicFloor s):=zpow_le_zpow_right₀ (by norm_num) hu
  exact (not_lt_of_ge (he.trans ((dyadicFloor_bounds hs).1.trans hst))) (dyadicFloor_bounds (hs.trans_le hst)).2
end
end R324
