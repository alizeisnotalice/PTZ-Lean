import R324.ActualAngularUnboundedLp
import R324.ActualPlanarTransferAllLp
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n N:ℕ}
theorem actual_Lp_finite_variation {p q:ℝ}(hp:1<p)(hq:2<q)(r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(hZero:(∫z,Ω z ∂sphereLaw n)=0)
    {A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(finiteVariationPower (fun i=>angularTruncation Ω f (r i) R x) q)^(p/q))≤
      ENNReal.ofReal ((4*planarAllC 1 p q*A*L)^p):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hF:=hInput.trans_lt ENNReal.ofReal_lt_top
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀i:Time N,Tendsto
      (fun m=>angularTruncation Ω (angularClip f m) (r i) R x) atTop
      (𝓝 (angularTruncation Ω f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>angularClip_annulus_ae_limit_Lp hmΩ hΩ hmf hp hF (hR i).1
  have h:=actual_gauge_path_ae_limit volume 1
    (fun m x i=>angularTruncation Ω (angularClip f m) (r i) R x)
    (fun x i=>angularTruncation Ω f (r i) R x)
    (fun m i=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r i) R)
    hAE (by linarith:0<p) hq (lam:=1) (by norm_num) (ENNReal.ofReal ((4*planarAllC 1 p q*A*L)^p)) (fun m=>by
      simp_rw [pathNorm_pow_var]
      exact actual_dim_free_finite_variation_transfer hp.le (by linarith:1≤q) (planarAllC_pos _ hp hq)
        (actual_PlanarFiniteVariationAt_all hp hq) r R hr hR hmΩ (angularClip_measurable hmf m)
        hZero (angularClip_bound f m) hA hL hMod ((angularClip_Lp_le f m (by linarith)).trans hInput))
  simpa only [pathNorm_pow_var] using h
theorem actual_Lp_finite_jump {p q:ℝ}(hp:1<p)(hq:2<q)(r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(hZero:(∫z,Ω z ∂sphereLaw n)=0)
    {A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>angularTruncation Ω f (r i) R x) lam:ℝ≥0∞))^(p/2))≤
      jumpSumC p*ENNReal.ofReal ((4*planarAllC 2 p q*A*L)^p):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hF:=hInput.trans_lt ENNReal.ofReal_lt_top
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀i:Time N,Tendsto
      (fun m=>angularTruncation Ω (angularClip f m) (r i) R x) atTop
      (𝓝 (angularTruncation Ω f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>angularClip_annulus_ae_limit_Lp hmΩ hΩ hmf hp hF (hR i).1
  have h:=actual_gauge_path_ae_limit volume 2
    (fun m x i=>angularTruncation Ω (angularClip f m) (r i) R x)
    (fun x i=>angularTruncation Ω f (r i) R x)
    (fun m i=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r i) R)
    hAE (by linarith:0<p) hq hlam (jumpSumC p*ENNReal.ofReal ((4*planarAllC 2 p q*A*L)^p)) (fun m=>by
      let W:=4*planarAllC 2 p q*A*L
      have hW:0<W:=by unfold W;have:=planarAllC_pos (2:Fin 3) hp hq;positivity
      have hJ:=actual_dim_free_finite_jump_transfer (r:=heatJumpR p) (s:=p/2) (by linarith) (heatJumpR_one_le p)
        (heatJumpR_lt_two hp) (heatJumpR_mul_half hp) (planarAllC_pos _ hp hq) (actual_PlanarFiniteJumpAt_all hp hq)
        r R hr hR hmΩ (angularClip_measurable hmf m) hZero (angularClip_bound f m) hA hL (lam:=lam/4) (by positivity)
        hMod (by rw [show 2*(p/2)=p by ring];exact (angularClip_Lp_le f m (by linarith)).trans hInput)
      rw [show 4*(lam/4)=lam by ring] at hJ
      change positiveMoment volume (p/2) _≤ENNReal.ofReal ((W/(lam/4))^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2) at hJ
      have hMo:=(positiveMoment_le_iff volume (show 0<p/2 by linarith) _ _).1 hJ
      simp_rw [pathNorm_pow_jump,ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤p/2)]
      have hm:=jumpCount_ennreal_measurable (fun x i=>angularTruncation Ω (angularClip f m) (r i) R x)
         (fun i=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r i) R) lam
      rw [lintegral_const_mul _ (hm.pow_const (p/2))]
      refine (mul_le_mul_left' hMo _).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),show W/(lam/4)=4*W/lam by ring]
      rw [show ENNReal.ofReal (lam^2)^(p/2)*(ENNReal.ofReal ((4*W/lam)^(2*min 1 (p/2)))^(max 1 (p/2))*
        geometricJumpFactor (heatJumpR p) (p/2)^(max 1 (p/2)))=
        geometricJumpFactor (heatJumpR p) (p/2)^(max 1 (p/2))*(ENNReal.ofReal (lam^2)^(p/2)*ENNReal.ofReal ((4*W/lam)^(2*min 1 (p/2)))^(max 1 (p/2))) by ring]
      rw [normalized_jump_scale p (4*W) lam hp (by positivity) hlam,Real.mul_rpow (by norm_num) hW.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),←ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith),ENNReal.ofReal_ofNat]
      unfold jumpSumC W
      ring)
  simpa only [pathNorm_pow_jump] using h
end
end R324
