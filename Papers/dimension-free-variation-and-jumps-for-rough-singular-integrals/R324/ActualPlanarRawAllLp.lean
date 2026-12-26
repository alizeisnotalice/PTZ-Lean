import R324.ActualPlanarPhysicalAllLp
import R324.ActualPlanarRawVariationL2
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
lemma inputCutoff_pointwise_tendsto (f:Plane→ℂ)(x:Plane):
    Tendsto (fun n=>inputCutoff f n x) atTop (𝓝 (f x)):=by
  obtain ⟨k,hk⟩:=exists_nat_ge ‖x‖
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  have hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1):=by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [show (k:ℝ)≤n by exact_mod_cast hn]
  simp [inputCutoff,hx]
lemma inputCutoff_power_le (f:Plane→ℂ)(n:ℕ){p:ℝ}(hp:0<p)(x:Plane):
    ‖inputCutoff f n x‖^p≤‖f x‖^p:=by
  unfold inputCutoff
  by_cases hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1)
  · simp [hx]
  · simp [hx,Real.zero_rpow hp.ne',Real.rpow_nonneg]
lemma actual_inputCutoff_physical_ae_limit {K:Circle→ℂ}{f:Plane→ℂ}
    (hmK:Measurable K)(hK:Integrable K circleProb)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {u v:ℝ}(hu:0<u):
    ∀ᵐx:Plane∂volume,Tendsto (fun n=>euclideanPlaneAnnulus K (inputCutoff f n) u v x) atTop
      (𝓝 (euclideanPlaneAnnulus K f u v x)):=by
  let ν:=physicalAnnulusMeasure u v
  haveI:SigmaFinite ν:=by unfold ν physicalAnnulusMeasure;infer_instance
  have hg:∀n,Measurable (inputCutoff f n):=fun n=>inputCutoff_measurable hmf n
  have hBound:∀n x,‖inputCutoff f n x‖≤M:=fun n x=>inputCutoff_bound hM n x
  have h:=actual_shiftConvolution_ae_limit ν (annulusWeight_measurable hmK) (physicalAnnulusWeight_integrable hK hu)
    physicalAnnulusShift_measurable (inputCutoff f) f hg hmf hBound (Eventually.of_forall (inputCutoff_pointwise_tendsto f))
  filter_upwards [h] with x hx
  simp_rw [actual_physicalAnnulus_eq_shift hmK hK (hg _) (hBound _) hu x,actual_physicalAnnulus_eq_shift hmK hK hmf hM hu x]
  exact hx
theorem actual_planar_unit_bounded_all_radii_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>euclideanPlaneAnnulus K f (r i) R x))^p)≤
      planarAllRadiiMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  let g:=inputCutoff f
  have hB:∀n,BoundedData volume (g n):=fun n=>⟨inputCutoff_measurable hmf n,inputCutoff_integrable hmf hM n,
    M,le_trans (norm_nonneg _) (hM 0),inputCutoff_bound hM n⟩
  refine actual_gauge_path_ae_limit volume kind (fun n x i=>euclideanPlaneAnnulus K (g n) (r i) R x)
    (fun x i=>euclideanPlaneAnnulus K f (r i) R x)
    (fun n i=>euclideanPlaneAnnulus_measurable hmK hK (inputCutoff_measurable hmf n) (inputCutoff_bound hM n) (hr0 i))
    (ae_all_iff.mpr fun i=>actual_inputCutoff_physical_ae_limit hmK hK hmf hM (hr0 i))
    (by linarith) hq hlam _ (fun n=>?_)
  exact (actual_planar_unit_all_radii_Lp hmK hZero hMod kind r hr hr0 R hR (hB n) hp hq hlam).trans
    (mul_le_mul_left' (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (inputCutoff_power_le f n (by linarith) x)) _)
theorem actual_planar_unit_raw_all_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>planeAnnulus K g (r i) R x))^p)≤
      planarAllRadiiMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  let e:Plane≃Vec 2:=WithLp.equiv 2 (Fin 2→ℝ)
  have hMP:MeasurePreserving e (volume:Measure Plane) (volume:Measure (Vec 2)):=PiLp.volume_preserving_equiv (Fin 2)
  let f:Plane→ℂ:=fun x=>g (e x)
  have hmf:Measurable f:=hmg.comp hMP.measurable
  have hfB:∀x,‖f x‖≤M:=fun x=>hM _
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have he:∀i x,euclideanPlaneAnnulus K f (r i) R x=planeAnnulus K g (r i) R (e x):=by
    intro i x
    rw [actual_euclideanPlaneAnnulus_eq hmK hK hmf hfB (hr0 i) (hR i)]
    congr 1
  have h:=actual_planar_unit_bounded_all_radii_Lp hmK hZero hMod kind r hr hr0 R hR hmf hfB hp hq hlam
  simp_rw [he] at h
  let F:Vec 2→ℝ≥0∞:=fun x=>(pathNorm kind q lam (fun i=>planeAnnulus K g (r i) R x))^p
  let G:Vec 2→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖g x‖^p)
  have hF:Measurable F:=(pathNorm_measurable _ _ _ _ (fun i=>planeAnnulus_measurable hmK hmg (r i) R)).pow_const p
  have hG:Measurable G:=hmg.norm.pow_const p |>.ennreal_ofReal
  change (∫⁻x:Plane,F (e x))≤planarAllRadiiMomentC kind p q*(∫⁻x:Plane,G (e x)) at h
  rw [←lintegral_map hF hMP.measurable,←lintegral_map hG hMP.measurable,hMP.map_eq] at h
  exact h

theorem actual_planar_raw_all_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0){A:ℝ}(hA:0<A)(hMod:orliczModular circleProb K A≤1)
    (kind:Fin 3)(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>planeAnnulus K g (r i) R x))^p)≤
      planarAllRadiiMomentC kind p q*(ENNReal.ofReal A)^p*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  let Q:Circle→ℂ:=fun z=>A⁻¹•K z
  have hmQ:Measurable Q:=measurable_const.smul hmK
  have hQ0:∫z,Q z ∂circleProb=0:=by unfold Q;rw [integral_smul,hZero,smul_zero]
  have hQM:orliczModular circleProb Q 1≤1:=by
    unfold orliczModular at *
    simpa only [Q,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA),div_one,div_eq_mul_inv,inv_one,mul_one,mul_comm] using hMod
  have h:=actual_planar_unit_raw_all_Lp hmQ hQ0 hQM kind r hr hr0 R hR hmg hM hp hq (lam:=lam/A) (by positivity)
  have hKQ:K=fun z=>A•Q z:=by funext z;unfold Q;rw [smul_smul,mul_inv_cancel₀ hA.ne',one_smul]
  have he:∀x,pathNorm kind q lam (fun i=>planeAnnulus K g (r i) R x)=
      ENNReal.ofReal A*pathNorm kind q (lam/A) (fun i=>planeAnnulus Q g (r i) R x):=by
    intro x
    conv_lhs=>rw [show lam=A*(lam/A) by field_simp,hKQ]
    simp_rw [planeAnnulus_kernel_smul]
    exact pathNorm_scale kind q (lam/A) _ hA hq
  simp_rw [he,ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
  rw [lintegral_const_mul _ ((pathNorm_measurable _ _ _ _ (fun i=>planeAnnulus_measurable hmQ hmg (r i) R)).pow_const p)]
  exact (mul_le_mul_left' h _).trans_eq (by ring)
end
end R324
