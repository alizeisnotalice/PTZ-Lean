import R324.ActualPrincipalValue
namespace R324
open MeasureTheory Set Filter Finset Complex Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {n:ℕ}

lemma actualFullAngularMaxSq_ge (Ω f:Vec (n+2)→ℂ)(x:Vec (n+2)){u v:ℝ}(hu:0<u)(hv:0<v):
    ENNReal.ofReal (‖angularTruncation Ω f u v x‖^2)≤actualFullAngularMaxSq Ω f x:=by
  unfold actualFullAngularMaxSq
  exact le_iSup_of_le ⟨u,hu⟩ (le_iSup (fun v:{v:ℝ // 0<v}=>ENNReal.ofReal (‖angularTruncation Ω f u v x‖^2)) ⟨v,hv⟩)

lemma principalValue_norm_le_max {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}{P:ℂ}
    (h:Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 P)):
    ENNReal.ofReal (‖P‖^2)≤actualFullAngularMaxSq Ω f x:=by
  have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((h.comp principalRadiusSequence_tendsto).norm.pow 2)
  exact le_of_tendsto ht (Eventually.of_forall fun m=>actualFullAngularMaxSq_ge Ω f x (by change 0<1/((m:ℝ)+1);positivity) (by change 0<(m:ℝ)+1;positivity))

/-- Strong L² principal limit, with the same dimension-free actual
maximal bound and all real positive ε↓0 and R↑∞. -/
theorem actual_L2_principal_value_strong {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^2))≤ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2))∧
      Tendsto (fun p:ℝ×ℝ=>∫⁻x,ENNReal.ofReal (‖angularTruncation Ω f p.1 p.2 x-P x‖^2)) principalRadiusFilter (𝓝 0):=by
  obtain ⟨P,hP,hAE⟩:=actual_L2_principal_measurable hmΩ hmf hZero hA hL hMod hInput
  have hF:=hInput.trans_lt ENNReal.ofReal_lt_top
  have hMax:=actual_L2_full_max hmΩ hmf hZero hA hMod hF
  have hMfinite:(∫⁻x,actualFullAngularMaxSq Ω f x)<⊤:=hMax.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr planarUnitMaxBudget_finite)) hF)
  have hB:∀ᵐx:Vec (n+2)∂volume,ENNReal.ofReal (‖P x‖^2)≤actualFullAngularMaxSq Ω f x:=
    hAE.mono fun x hx=>principalValue_norm_le_max hx
  refine ⟨P,hP,hAE,(lintegral_mono_ae hB).trans hMax,?_⟩
  haveI:(𝓝[>] (0:ℝ)).IsCountablyGenerated:=by unfold nhdsWithin;infer_instance
  haveI:(atTop:Filter ℝ).IsCountablyGenerated:=atTop_isCountablyGenerated_of_archimedean
  haveI:principalRadiusFilter.IsCountablyGenerated:=Filter.prod.isCountablyGenerated _ _
  let E:ℝ×ℝ→Vec (n+2)→ℝ≥0∞:=fun p x=>ENNReal.ofReal (‖angularTruncation Ω f p.1 p.2 x-P x‖^2)
  have hE:∀p:ℝ×ℝ,Measurable (E p):=fun p=>((angularTruncation_any_measurable hmΩ hmf p.1 p.2).sub hP).norm.pow_const 2 |>.ennreal_ofReal
  have hDom:∀ᶠp:ℝ×ℝ in principalRadiusFilter,∀ᵐx:Vec (n+2)∂volume,E p x≤4*actualFullAngularMaxSq Ω f x:=by
    filter_upwards [principalRadiusFilter_good] with p hp
    filter_upwards [hB] with x hx
    have h1:‖angularTruncation Ω f p.1 p.2 x-P x‖^2≤
       2*(‖angularTruncation Ω f p.1 p.2 x‖^2+‖P x‖^2):=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith only [sq_nonneg (‖angularTruncation Ω f p.1 p.2 x‖-‖P x‖)])
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact (mul_le_mul_left' (add_le_add (actualFullAngularMaxSq_ge Ω f x hp.1 (hp.1.trans_le hp.2)) hx) 2).trans_eq (by ring)
  have hDomFin:(∫⁻x,4*actualFullAngularMaxSq Ω f x)≠⊤:=by
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_ne_top (by norm_num) hMfinite.ne
  have hLim:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p=>E p x) principalRadiusFilter (𝓝 0):=by
    filter_upwards [hAE] with x hx
    have hC:Tendsto (fun _:ℝ×ℝ=>P x) principalRadiusFilter (𝓝 (P x)):=tendsto_const_nhds
    have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx.sub hC).norm.pow 2)
    simpa using ht
  simpa only [E,lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence
    (fun x=>4*actualFullAngularMaxSq Ω f x) (Eventually.of_forall hE) hDom hDomFin hLim
end
end R324
