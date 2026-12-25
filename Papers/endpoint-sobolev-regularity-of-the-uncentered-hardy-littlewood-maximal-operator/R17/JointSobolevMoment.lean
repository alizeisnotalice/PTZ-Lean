import R17.JointValueMoment
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]
theorem actual_BV_sobolev_moment_budget (hd:2≤d) {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤u x)(G:R136.PolarGradient univ u) {η:ℝ}(hη:0<η):
    (∫⁻x,ENNReal.ofReal (u x ^ R136.bvSobolevExponent d) ∂volume)≤R136.bvSobolevConstant d*(ENNReal.ofReal ((G.mass univ).toReal+η))^(R136.bvSobolevExponent d):=by
  let p:=R136.bvSobolevExponent d
  have hp:0<p:=(zero_lt_one.trans (bvSobolevExponent_gt_one hd))
  let ε:=fun j:ℕ=>min η (1/((j:ℝ)+1))
  have hε(j:ℕ):0<ε j:=lt_min hη (by positivity)
  have hε1(j:ℕ):ε j≤η:=min_le_left _ _
  have hεT:Tendsto ε atTop (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun j=>(hε j).le) (fun _=>min_le_right _ _)
  choose f hfs hfK hfN hfE hfD using (fun j=>actual_BV_smooth_compact_approx hu hN G (hε j))
  have hfi(j:ℕ):Integrable (f j) volume:=(hfs j).continuous.integrable_of_hasCompactSupport (hfK j)
  have hSN:Tendsto (fun j=>eLpNorm (f j-u) 1 volume) atTop (𝓝 0):=by
    have HT:Tendsto (fun j=>ENNReal.ofReal (ε j)) atTop (𝓝 0):=by
      simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (show Tendsto ε atTop (𝓝 (0:ℝ)) from hεT)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds HT (fun _=>zero_le _)
    intro j
    have hI:Integrable (fun x=>|f j x-u x|) volume:=((hfi j).sub hu).abs
    change eLpNorm (f j-u) 1 volume≤ENNReal.ofReal (ε j)
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp_rw [←ofReal_norm_eq_enorm,Real.norm_eq_abs,Pi.sub_apply]
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hfE j).le
  have hMeasure:=tendstoInMeasure_of_tendsto_eLpNorm (p:=1) (one_ne_zero: (1:ℝ≥0∞)≠0)
    (fun j=>(hfi j).aestronglyMeasurable) hu.aestronglyMeasurable hSN
  obtain ⟨ns,hns,hAe⟩:=hMeasure.exists_seq_tendsto_ae
  have hpC:Real.HolderConjugate (Module.finrank ℝ (X d)) p:=by
    rw [finrank_euclideanSpace_fin]
    exact .conjExponent (by exact_mod_cast (show 1<d by omega))
  let F:=fun j x=>ENNReal.ofReal (f (ns j) x)^p
  let K:=R136.bvSobolevConstant d*(ENNReal.ofReal ((G.mass univ).toReal+η))^p
  have hK:K<⊤:=ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (R136.bvSobolevConstant_finite d))
    (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
  have hMeas(j:ℕ):Measurable (F j):=(hfs (ns j)).continuous.measurable.ennreal_ofReal.pow_const p
  have hF(j:ℕ):(∫⁻x,F j x ∂volume)≤K:=by
    have H:=lintegral_pow_le_pow_lintegral_fderiv (volume:Measure (X d)) (hfs (ns j)) (hfK (ns j)) hpC
    simp_rw [←ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg (hfN (ns j) _)] at H
    have hDi:Integrable (fun x=>‖fderiv ℝ (f (ns j)) x‖) volume:=
      lipschitz_compact_derivative_norm_integrable
        (Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport (hfK (ns j)) (hfs (ns j)) (by norm_num))) (hfK (ns j))
    have hD: (∫⁻x,ENNReal.ofReal ‖fderiv ℝ (f (ns j)) x‖ ∂volume)≤
        ENNReal.ofReal ((G.mass univ).toReal+η):=by
      rw [←ofReal_integral_eq_lintegral_ofReal hDi (Eventually.of_forall fun _=>norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have HH:=hfD (ns j)
      simp_rw [gradient_norm_eq] at HH
      linarith [hε1 (ns j)]
    change (∫⁻x,F j x)≤K
    refine H.trans ?_
    exact mul_le_mul (le_max_right _ _) (ENNReal.rpow_le_rpow hD hp.le) (zero_le _) (zero_le _)
  have hLim:∀ᵐ x ∂volume,liminf (fun j=>F j x) atTop=ENNReal.ofReal (u x ^ p):=by
    filter_upwards [hAe] with x hx
    have H:=((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx))
    exact H.liminf_eq.trans (ENNReal.ofReal_rpow_of_nonneg (hN x) hp.le)
  calc
    (∫⁻x,ENNReal.ofReal (u x ^ R136.bvSobolevExponent d))=∫⁻x,liminf (fun j=>F j x) atTop:=
      lintegral_congr_ae (hLim.mono fun _ hx=>hx.symm)
    _≤liminf (fun j=>∫⁻x,F j x) atTop:=lintegral_liminf_le hMeas
    _≤K:=liminf_le_of_le (h:=fun b hb=>by obtain ⟨j,hj⟩:=hb.exists;exact hj.trans (hF j))
    _=_:=rfl


/-- Exact endpoint Sobolev moment bound, with no additive error. -/
theorem actual_BV_sobolev_moment_exact (hd:2≤d) {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤u x)(G:R136.PolarGradient univ u):
    qMoment (R136.bvSobolevExponent d) u≤R136.bvSobolevConstant d*
      (G.mass univ)^(R136.bvSobolevExponent d):=by
  let p:=R136.bvSobolevExponent d
  have hp:0<p:=zero_lt_one.trans (bvSobolevExponent_gt_one hd)
  let η:=fun n:ℕ=>1/((n:ℝ)+1)
  have hη(n:ℕ):0<η n:=by unfold η;positivity
  have hT:Tendsto (fun n=>R136.bvSobolevConstant d*(ENNReal.ofReal ((G.mass univ).toReal+η n))^p)
      atTop (𝓝 (R136.bvSobolevConstant d*(G.mass univ)^p)):=by
    have h:=((tendsto_const_nhds (x:=(G.mass univ).toReal)).add
      (show Tendsto η atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat))
    have h1:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    rw [add_zero,ENNReal.ofReal_toReal G.finite.ne] at h1
    exact (ENNReal.continuous_const_mul (R136.bvSobolevConstant_finite d)).continuousAt.tendsto.comp
      ((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp h1)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hT
  intro n
  unfold qMoment
  simp_rw [abs_of_nonneg (hN _)]
  exact actual_BV_sobolev_moment_budget hd hu hN G (hη n)
end
end R17
