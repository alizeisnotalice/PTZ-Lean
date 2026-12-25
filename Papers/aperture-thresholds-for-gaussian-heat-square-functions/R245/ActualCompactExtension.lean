import R245.ActualComparison
import Mathlib.MeasureTheory.Function.ContinuousMapDense
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma inputEnergy_eq_eLpNorm_pow {d:ℕ} (p:ℝ) (hp:0<p) (f:HeatSpace d→ℂ):
    complexInputEnergy p f=(eLpNorm f (ENNReal.ofReal p) volume)^p:=by
  rw [eLpNorm_eq_lintegral_rpow_enorm (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,←ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one]
  rfl

lemma energy_finite_of_MemLp {d:ℕ} (p:ℝ) (hp:0<p) {f:HeatSpace d→ℂ} (hf:MemLp f (ENNReal.ofReal p) volume):
    complexInputEnergy p f<⊤:=by
  rw [inputEnergy_eq_eLpNorm_pow p hp]
  exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hp.le hf.2.ne)

lemma heatGrad_difference_Lp {d:ℕ} (t p:ℝ) (ht:0<t) (hp:1<p)
    {f g:HeatSpace d→ℂ} (hf:Measurable f) (hg:Measurable g)
    (hfL:MemLp f (ENNReal.ofReal p) volume) (hgL:MemLp g (ENNReal.ofReal p) volume)
    (i:Fin d) (x:HeatSpace d):
    ‖heatGrad t f i x-heatGrad t g i x‖ₑ≤
      ((∫⁻ y:HeatSpace d,‖heatDK t i x y‖ₑ^p.conjExponent)^(1/p.conjExponent))*
      eLpNorm (f-g) (ENNReal.ofReal p) volume:=by
  have hp':0<p:=by linarith
  have hfI:=heatDK_times_Lp_integrable t ht i x p hp hf (energy_finite_of_MemLp p hp' hfL)
  have hgI:=heatDK_times_Lp_integrable t ht i x p hp hg (energy_finite_of_MemLp p hp' hgL)
  have he:heatGrad t f i x-heatGrad t g i x=∫ y:HeatSpace d,(heatDK t i x y:ℂ)*(f y-g y):=by
    change (∫ y:HeatSpace d,(heatDK t i x y:ℂ)*f y)-(∫ y:HeatSpace d,(heatDK t i x y:ℂ)*g y)=_
    rw [←integral_sub hfI hgI]
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [he]
  have hm:Measurable (heatDK t i x):=by unfold heatDK heatKernel heat1;fun_prop
  have hmul (y:HeatSpace d):‖(heatDK t i x y:ℂ)*(f y-g y)‖ₑ=‖heatDK t i x y‖ₑ*‖(f-g) y‖ₑ:=by
    rw [enorm_mul,←ofReal_norm_eq_enorm,Complex.norm_real,ofReal_norm_eq_enorm];rfl
  have hc:Real.HolderConjugate p p.conjExponent:=Real.HolderConjugate.conjExponent hp
  calc
    _≤∫⁻ y:HeatSpace d,‖(heatDK t i x y:ℂ)*(f y-g y)‖ₑ:=enorm_integral_le_lintegral_enorm _
    _=∫⁻ y:HeatSpace d,‖heatDK t i x y‖ₑ*‖(f-g) y‖ₑ:=by simp_rw [hmul]
    _≤_:=by
      rw [eLpNorm_eq_lintegral_rpow_enorm (ne_of_gt (ENNReal.ofReal_pos.mpr hp')) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp'.le]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc.symm hm.enorm.aemeasurable (hf.sub hg).enorm.aemeasurable

lemma heatGrad_approx_limit {d:ℕ} (t p:ℝ) (ht:0<t) (hp:1<p)
    {f:HeatSpace d→ℂ} {g:ℕ→HeatSpace d→ℂ} (hf:Measurable f) (hg:∀ n,Measurable (g n))
    (hfL:MemLp f (ENNReal.ofReal p) volume) (hgL:∀ n,MemLp (g n) (ENNReal.ofReal p) volume)
    (hε:Tendsto (fun n=>eLpNorm (g n-f) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (i:Fin d) (x:HeatSpace d):
    Tendsto (fun n=>heatGrad t (g n) i x) atTop (𝓝 (heatGrad t f i x)):=by
  let B:ℝ≥0∞:=(∫⁻ y:HeatSpace d,‖heatDK t i x y‖ₑ^p.conjExponent)^(1/p.conjExponent)
  have hc:Real.HolderConjugate p p.conjExponent:=Real.HolderConjugate.conjExponent hp
  have hB:B≠⊤:=ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hc.symm.nonneg)
    (heatDK_row_power_finite t ht i x _ hc.symm.lt).ne
  have hlim:Tendsto (fun n=>B*eLpNorm (g n-f) (ENNReal.ofReal p) volume) atTop (𝓝 0):=by
    simpa using ENNReal.Tendsto.const_mul hε (Or.inr hB)
  have he:Tendsto (fun n=>‖heatGrad t (g n) i x-heatGrad t f i x‖ₑ) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _=>zero_le _)
      (fun n=>heatGrad_difference_Lp t p ht hp (hg n) hf (hgL n) hfL i x)
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [Function.comp_apply,toReal_enorm',ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he

lemma actualQ_approx_liminf {d:ℕ} (lam t:ℝ) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} {g:ℕ→HeatSpace d→ℂ} (hfm:Measurable f) (hgm:∀ n,Measurable (g n))
    (hlim:∀ i x,Tendsto (fun n=>heatGrad t (g n) i x) atTop (𝓝 (heatGrad t f i x)))
    (x:HeatSpace d):actualQ lam t f x≤liminf (fun n=>actualQ lam t (g n) x) atTop:=by
  have hsq (y:HeatSpace d):Tendsto (fun n=>ENNReal.ofReal (heatGradSq t (g n) y)) atTop
      (𝓝 (ENNReal.ofReal (heatGradSq t f y))):=by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    unfold heatGradSq
    exact tendsto_finset_sum _ fun i _=>((hlim i y).norm.pow 2)
  by_cases hz:lam=0
  · subst lam
    simp only [actualQ,zero_mul,heatPos_zero]
    rw [(hsq x).liminf_eq]
  have hla':0<lam:=lt_of_le_of_ne hla (Ne.symm hz)
  have htp:0<lam*t:=mul_pos hla' ht
  let μ:=heatProbability (lam*t) x
  have he (v:HeatSpace d→ℂ) (hv:Measurable v):actualQ lam t v x=∫⁻ y,ENNReal.ofReal (heatGradSq t v y) ∂μ:=
    heatPos_prob_integral _ htp (heatGradSq_measurable t hv).ennreal_ofReal x
  rw [he f hfm]
  simp_rw [he _ (hgm _)]
  have hmeas (n:ℕ):Measurable (fun y=>ENNReal.ofReal (heatGradSq t (g n) y)):=
    (heatGradSq_measurable t (hgm n)).ennreal_ofReal
  have hh (y:HeatSpace d):ENNReal.ofReal (heatGradSq t f y)=
      liminf (fun n=>ENNReal.ofReal (heatGradSq t (g n) y)) atTop:=(hsq y).liminf_eq.symm
  simp_rw [hh]
  exact lintegral_liminf_le hmeas

lemma squareEnergy_approx_liminf {d:ℕ} (lam p:ℝ) (hla:0≤lam) (hp:1<p)
    {f:HeatSpace d→ℂ} {g:ℕ→HeatSpace d→ℂ} (hfm:Measurable f) (hgm:∀ n,Measurable (g n))
    (hlim:∀ t,0<t→∀ i x,Tendsto (fun n=>heatGrad t (g n) i x) atTop (𝓝 (heatGrad t f i x))):
    squareOutputEnergy p lam f≤liminf (fun n=>squareOutputEnergy p lam (g n)) atTop:=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  have hm (v:HeatSpace d→ℂ) (hv:Measurable v) (x:HeatSpace d):
      Measurable (fun t=>actualQ lam t v x):=(actualQ_joint_measurable lam hv).comp measurable_prodMk_right
  have hJ (x:HeatSpace d):
      (∫⁻ t,actualQ lam t f x ∂μ)≤liminf (fun n=>∫⁻ t,actualQ lam t (g n) x ∂μ) atTop:=by
    apply le_trans _ (lintegral_liminf_le (fun n=>hm _ (hgm n) x))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact actualQ_approx_liminf lam t hla ht hfm hgm (hlim t ht) x
  have hpow (x:HeatSpace d):
      (actualSquare lam f x)^p≤liminf (fun n=>(actualSquare lam (g n) x)^p) atTop:=by
    simp only [actualSquare,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    have he:=Monotone.map_liminf_of_continuousAt (F:=atTop)
      (f:=fun a:ℝ≥0∞=>a^(p/2)) (fun a b hab=>ENNReal.rpow_le_rpow hab (by linarith))
      (fun n=>∫⁻ t,actualQ lam t (g n) x ∂μ) ENNReal.continuous_rpow_const.continuousAt
    exact (ENNReal.rpow_le_rpow (hJ x) (by linarith)).trans_eq he
  unfold squareOutputEnergy
  apply le_trans (lintegral_mono hpow)
  exact lintegral_liminf_le (fun n=>(actualSquare_measurable lam (hgm n)).pow_const _)

/-- Extend the actual continuous compactly supported test inequality to
all actual Lp functions, by compact density and two Fatou steps. -/
theorem heatLp_extend_compact {d:ℕ} (p lam:ℝ) (hp:1<p) (hla:0≤lam) (C:ℝ≥0∞) (hC:C≠⊤)
    (h:∀ f:HeatSpace d→ℂ,Continuous f→HasCompactSupport f→MemLp f (ENNReal.ofReal p) volume→
      squareOutputEnergy p lam f≤C^p*complexInputEnergy p f):
    heatAdmissible d p lam C:=by
  intro f hf
  let u:=hf.aestronglyMeasurable.mk f
  have hum:Measurable u:=hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he:f=ᵐ[volume]u:=hf.aestronglyMeasurable.ae_eq_mk
  have hu:MemLp u (ENNReal.ofReal p) volume:=MemLp.ae_eq he hf
  rw [actualOutputEnergy_ae_congr p lam he,actualInputEnergy_ae_congr p he]
  let ε:ℕ→ℝ≥0∞:=fun n=>ENNReal.ofReal (1/((n:ℝ)+1))
  have heps (n:ℕ):ε n≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hex (n:ℕ):∃ g:HeatSpace d→ℂ,HasCompactSupport g∧eLpNorm (u-g) (ENNReal.ofReal p) volume≤ε n∧
      Continuous g∧MemLp g (ENNReal.ofReal p) volume:=
    hu.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top (heps n)
  choose g hgc hgd hgcont hgL using hex
  have hgm (n:ℕ):Measurable (g n):=(hgcont n).measurable
  have hεlim:Tendsto ε atTop (𝓝 0):=by
    have hlim:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=
      by simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa [ε] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hlim:Tendsto (fun n=>eLpNorm (g n-u) (ENNReal.ofReal p) volume) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεlim (fun _=>zero_le _)
      (fun n=>by rw [eLpNorm_sub_comm];exact hgd n)
  have hs:=squareEnergy_approx_liminf lam p hla hp hum hgm
    (fun t ht i x=>heatGrad_approx_limit t p ht hp hum hgm hu hgL hlim i x)
  have hp':0<p:=by linarith
  have hp1:1≤ENNReal.ofReal p:=by
    rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hp.le
  have htri (n:ℕ):eLpNorm (g n) (ENNReal.ofReal p) volume≤eLpNorm u (ENNReal.ofReal p) volume+ε n:=by
    have ht:=eLpNorm_add_le (μ:=volume) hum.aestronglyMeasurable ((hgm n).sub hum).aestronglyMeasurable hp1
    change eLpNorm (u+(g n-u)) (ENNReal.ofReal p) volume≤eLpNorm u (ENNReal.ofReal p) volume+
      eLpNorm (g n-u) (ENNReal.ofReal p) volume at ht
    rw [show u+(g n-u)=g n by funext y;simp] at ht
    exact ht.trans (add_le_add_left (by rw [eLpNorm_sub_comm];exact hgd n) _)
  let D:=eLpNorm u (ENNReal.ofReal p) volume
  have hD:D≠⊤:=hu.2.ne
  have hgb (n:ℕ):squareOutputEnergy p lam (g n)≤C^p*(D+ε n)^p:=
    (h _ (hgcont n) (hgc n) (hgL n)).trans (by rw [inputEnergy_eq_eLpNorm_pow p hp'];exact mul_le_mul_left' (ENNReal.rpow_le_rpow (htri n) hp'.le) _)
  have hlimB:Tendsto (fun n=>C^p*(D+ε n)^p) atTop (𝓝 (C^p*D^p)):=by
    have hlimD:Tendsto (fun n=>D+ε n) atTop (𝓝 D):=by simpa only [add_zero] using Filter.Tendsto.const_add D hεlim
    exact ENNReal.Tendsto.const_mul (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hlimD)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hp'.le hC))
  rw [inputEnergy_eq_eLpNorm_pow p hp']
  exact hs.trans ((Filter.liminf_le_liminf (Eventually.of_forall hgb)).trans_eq hlimB.liminf_eq)

theorem actual_subcritical {d:ℕ} (p p0 lam:ℝ) (hp:1<p) (hp2:p<2) (hla:0≤lam)
    (hp0lo:1+lam/(1+lam)<p0) (hp0p:p0<p):
    heatAdmissible d p lam (subcriticalConstant p p0 lam):=by
  apply heatLp_extend_compact p lam hp hla _ ENNReal.ofReal_ne_top
  intro f hf hfc hfL
  have hp0:1<p0:=by linarith [div_nonneg hla (by linarith:0≤1+lam)]
  exact subcritical_upper_of_comparison p p0 lam hp hp2 hla hp0lo hp0p
    (hf.integrable_of_hasCompactSupport hfc) hf.measurable (energy_finite_of_MemLp p (by linarith) hfL)
    (heatComparison_compact p0 lam hp0 hla (by linarith) hf hfc)

#print axioms heatLp_extend_compact
#print axioms actual_subcritical
end
end R245
