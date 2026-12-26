import R324.ActualAngularUnboundedL2
import R324.ActualPlanarRawVariationL2
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {n N:ℕ}

def angularClip (f:Vec (n+2)→ℂ)(m:ℕ)(x:Vec (n+2)):ℂ:=if ‖f x‖≤(m:ℝ) then f x else 0
lemma angularClip_measurable {f:Vec (n+2)→ℂ}(hmf:Measurable f)(m:ℕ):Measurable (angularClip f m):=
  Measurable.ite (measurableSet_le hmf.norm measurable_const) hmf measurable_const
lemma angularClip_bound (f:Vec (n+2)→ℂ)(m:ℕ)(x:Vec (n+2)):‖angularClip f m x‖≤(m:ℝ):=by
  unfold angularClip
  split_ifs <;> simp_all
lemma angularClip_norm_le (f:Vec (n+2)→ℂ)(m:ℕ)(x:Vec (n+2)):‖angularClip f m x‖≤‖f x‖:=by
  unfold angularClip
  split_ifs <;> simp
lemma angularClip_tendsto (f:Vec (n+2)→ℂ)(x:Vec (n+2)):Tendsto (fun m=>angularClip f m x) atTop (𝓝 (f x)):=by
  obtain ⟨k,hk⟩:=exists_nat_ge ‖f x‖
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with m hm
  unfold angularClip
  rw [if_pos (hk.trans (by exact_mod_cast hm))]
lemma angularClip_L2_le (f:Vec (n+2)→ℂ)(m:ℕ):
    (∫⁻x,ENNReal.ofReal (‖angularClip f m x‖^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
  lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (angularClip_norm_le f m x) 2)

theorem angularClip_annulus_ae_limit {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤){u v:ℝ}(hu:0<u):
    ∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>angularTruncation Ω (angularClip f m) u v x) atTop
      (𝓝 (angularTruncation Ω f u v x)):=by
  let ν:=angularAnnulusMeasure n u v
  filter_upwards [actual_angularJoint_integrable_ae hmΩ hΩ hmf hF (v:=v) hu] with x hx
  let g:ℕ→Vec (n+2)×ℝ→ℂ:=fun m p=>angularAnnulusWeight Ω p*angularClip f m (x-angularAnnulusShift p)
  let G:Vec (n+2)×ℝ→ℂ:=fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)
  have hg:∀m,Measurable (g m):=fun m=>(angularAnnulusWeight_measurable hmΩ).mul
    ((angularClip_measurable hmf m).comp (measurable_const.sub angularAnnulusShift_measurable))
  have hB:∀m p,‖g m p‖≤‖G p‖:=by
    intro m p
    unfold g G
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (angularClip_norm_le _ _ _) (norm_nonneg _)
  have hi:∀m,Integrable (g m) ν:=fun m=>hx.norm.mono' (hg m).aestronglyMeasurable (Eventually.of_forall (hB m))
  have he:∀m,angularTruncation Ω (angularClip f m) u v x=angularJointConvolution Ω (angularClip f m) u v x:=
    fun m=>angularTruncation_eq_joint x (hi m)
  simp_rw [he]
  rw [angularTruncation_eq_joint x hx]
  change Tendsto (fun m=>∫p,g m p ∂ν) atTop (𝓝 (∫p,G p ∂ν))
  apply tendsto_integral_of_dominated_convergence (bound:=fun p=>‖G p‖)
  · exact fun m=>(hg m).aestronglyMeasurable
  · exact hx.norm
  · exact fun m=>Eventually.of_forall (hB m)
  · exact Eventually.of_forall fun p=>(angularClip_tendsto f (x-angularAnnulusShift p)).const_mul (angularAnnulusWeight Ω p)

lemma angularTruncation_any_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(u v:ℝ):
    Measurable (fun x=>angularTruncation Ω f u v x):=by
  have h:Measurable (fun p:(Vec (n+2)×Vec (n+2))×ℝ=>p.2⁻¹•f (p.1.1-p.2•p.1.2)):=
    measurable_snd.inv.smul (hmf.comp (measurable_fst.fst.sub (measurable_snd.smul measurable_fst.snd)))
  have h':Measurable (fun p:Vec (n+2)×Vec (n+2)=>radialResponse f p.1 u v p.2):=
    (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc u v))).measurable
  unfold angularTruncation
  exact (((hmΩ.comp measurable_snd).mul h').stronglyMeasurable.integral_prod_right' (ν:=sphereLaw n)).measurable

/-- All actual L² data, no uniform pointwise bound. -/
theorem actual_L2_finite_max (r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A:ℝ}(hA:0<A)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    (∫⁻x,finiteAngularMaxSq Ω f r x)≤
      ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m=>finiteAngularMaxSq Ω (angularClip f m) r
  have hM:∀m,Measurable (F m):=fun m=>familyMaxSq_measurable _ (fun p=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r p.1) (r p.2))
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀p:Interval N,Tendsto
      (fun m=>angularTruncation Ω (angularClip f m) (r p.1) (r p.2) x) atTop
      (𝓝 (angularTruncation Ω f (r p.1) (r p.2) x)):=by
    rw [Filter.eventually_all]
    exact fun p=>angularClip_annulus_ae_limit hmΩ hΩ hmf hF (hr0 p.1)
  have hPt:∀ᵐx:Vec (n+2)∂volume,finiteAngularMaxSq Ω f r x≤liminf (fun m=>F m x) atTop:=by
    filter_upwards [hAE] with x hx
    apply familyMaxSq_le
    intro p
    have hT:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx p).norm.pow 2)
    rw [←hT.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun m=>familyMaxSq_ge (fun p:Interval N=>angularTruncation Ω (angularClip f m) (r p.1) (r p.2) x) p)
  refine (lintegral_mono_ae hPt).trans ((lintegral_liminf_le hM).trans ?_)
  have hAll:∀m,(∫⁻x,F m x)≤ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=fun m=>
    (actual_dim_free_finite_max_L2 r hr hr0 hmΩ (angularClip_measurable hmf m) hZero (angularClip_bound f m) hA hMod).trans
      (mul_le_mul_left' (angularClip_L2_le f m) _)
  exact (liminf_le_liminf (Eventually.of_forall hAll)).trans_eq (liminf_const _)

theorem actual_L2_finite_variation {q:ℝ}(hq:2<q)(r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(hZero:(∫z,Ω z ∂sphereLaw n)=0)
    {A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,(finiteVariationPower (fun i=>angularTruncation Ω f (r i) R x) q)^(2/q))≤
      ENNReal.ofReal ((4*planarVariationC2 q*A*L)^2):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hF:=hInput.trans_lt ENNReal.ofReal_lt_top
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀i:Time N,Tendsto
      (fun m=>angularTruncation Ω (angularClip f m) (r i) R x) atTop (𝓝 (angularTruncation Ω f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>angularClip_annulus_ae_limit hmΩ hΩ hmf hF (hR i).1
  exact actual_finite_variation_L2_ae_limit volume
    (fun m x i=>angularTruncation Ω (angularClip f m) (r i) R x)
    (fun x i=>angularTruncation Ω f (r i) R x)
    (fun m i=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r i) R)
    (by linarith:0<q) hAE _ (fun m=>actual_dim_free_finite_variation_L2 hq r R hr hR hmΩ
      (angularClip_measurable hmf m) hZero (angularClip_bound f m) hA hL hMod ((angularClip_L2_le f m).trans hInput))

theorem actual_L2_finite_jump (r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(hZero:(∫z,Ω z ∂sphereLaw n)=0)
    {A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,(finiteJumpCount (fun i=>angularTruncation Ω f (r i) R x) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((4*planarJumpC2*A*L/lam)^2)*geometricJumpFactor 1 1:=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hF:=hInput.trans_lt ENNReal.ofReal_lt_top
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀i:Time N,Tendsto
      (fun m=>angularTruncation Ω (angularClip f m) (r i) R x) atTop (𝓝 (angularTruncation Ω f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>angularClip_annulus_ae_limit hmΩ hΩ hmf hF (hR i).1
  let B:=ENNReal.ofReal ((4*planarJumpC2*A*L/lam)^2)*geometricJumpFactor 1 1
  let c:=ENNReal.ofReal ((4*lam)^2)
  have hc:0<c:=ENNReal.ofReal_pos.mpr (by positivity)
  have h:=actual_jump_L2_ae_limit volume
    (fun m x i=>angularTruncation Ω (angularClip f m) (r i) R x)
    (fun x i=>angularTruncation Ω f (r i) R x)
    (fun m i=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r i) R)
    hAE (show 0<4*lam by positivity) (c*B) (fun m=>mul_le_mul_left' (by
      have h:=actual_dim_free_finite_jump_L2 r R hr hR hmΩ (angularClip_measurable hmf m) hZero
        (angularClip_bound f m) hA hL hlam hMod ((angularClip_L2_le f m).trans hInput)
      simpa [positiveMoment,B] using h) c)
  exact (ENNReal.mul_le_mul_left hc.ne' ENNReal.ofReal_ne_top).1 h
end
end R324
