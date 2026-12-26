import R324.ActualFullMaxFromVariation
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
lemma actual_signedTail_limits_ae_Lp {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    ∀ᵐx:Vec (n+2)∂volume,angularLocalGood Ω f x∧
      ∃L0 Linf:ℂ,Tendsto (fun r=>angularSignedTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 L0)∧
        Tendsto (fun r=>angularSignedTail Ω f r x) atTop (𝓝 Linf):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hg:=actual_angularLocalGood_ae_Lp hmΩ hΩ hmf hp (hInput.trans_lt ENNReal.ofReal_lt_top)
  let F:Vec (n+2)→ℝ≥0∞:=fun x=>⨆m,gridVariationSq (fun r=>angularSignedTail Ω f r x) 3 m
  have hMe:Measurable F:=Measurable.iSup (fun m=>(finiteVariationPower_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _).pow_const _)
  have hEq:∀ᵐx:Vec (n+2)∂volume,actualFullAngularVariationSq Ω f 3 x=F x:=hg.mono (fun x hx=>
    allPositiveVariationSq_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) (by norm_num:0<(3:ℝ)))
  have hFin:(∫⁻x,(F x)^(p/2))<⊤:=by
    rw [←lintegral_congr_ae (hEq.mono fun x hx=>congrArg (fun z:ℝ≥0∞=>z^(p/2)) hx)]
    exact (actual_Lp_full_variation hp (q:=3) (by norm_num) hmΩ hmf hZero hA hL hMod hInput).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [hg,hEq,ae_lt_top (hMe.pow_const (p/2)) hFin.ne] with x hx hX hF
  have hFt:F x≠⊤:=by
    intro h
    rw [h,ENNReal.top_rpow_of_pos (by positivity:0<p/2)] at hF
    exact (lt_irrefl _ hF)
  exact ⟨hx,actual_finite_jumps_limits _ (fullVariation_finite_implies_jump_finite _ (by norm_num:0<(3:ℝ)) (by change actualFullAngularVariationSq Ω f 3 x≠⊤;rw [hX];exact hFt))⟩
theorem actual_Lp_infinite_tail_path {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    ∀ᵐx:Vec (n+2)∂volume,
      (∀r>0,Tendsto (fun R=>angularTruncation Ω f r R x) atTop (𝓝 (actualAngularTail Ω f r x)))∧
      (∀q:ℝ,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q=actualFullAngularVariationSq Ω f q x)∧
      (∀lam:ℝ,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam=actualFullAngularJumpCount Ω f lam x)∧
      ∃P:ℂ,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 P):=by
  filter_upwards [actual_signedTail_limits_ae_Lp hp hmΩ hmf hZero hA hL hMod hInput] with x hx
  obtain ⟨hg,L0,Linf,h0,hInf⟩:=hx
  refine ⟨?_,fun q=>actualAngularTail_fullVariation_eq hg hInf q,fun lam=>actualAngularTail_fullJump_eq hg hInf lam,L0-Linf,?_⟩
  · intro r hr
    rw [(actualAngularTail_limit_and_eq hg hInf hr).2]
    exact (actualAngularTail_limit_and_eq hg hInf hr).1
  · apply (h0.sub tendsto_const_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr
    exact (actualAngularTail_limit_and_eq hg hInf hr).2.symm
theorem actual_Lp_tail_variation {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))≤ENNReal.ofReal ((4*planarAllC 1 p q*A*L)^p):=by
  rw [lintegral_congr_ae ((actual_Lp_infinite_tail_path hp hmΩ hmf hZero hA hL hMod hInput).mono fun x hx=>
    congrArg (fun z:ℝ≥0∞=>z^(p/2)) (hx.2.1 q))]
  exact actual_Lp_full_variation hp hq hmΩ hmf hZero hA hL hMod hInput
theorem actual_Lp_tail_jump {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    (∫⁻x,(ENNReal.ofReal (lam^2)*allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))≤
      jumpSumC p*ENNReal.ofReal ((4*planarAllC 2 p q*A*L)^p):=by
  rw [lintegral_congr_ae ((actual_Lp_infinite_tail_path hp hmΩ hmf hZero hA hL hMod hInput).mono fun x hx=>
    congrArg (fun z:ℝ≥0∞=>(ENNReal.ofReal (lam^2)*z)^(p/2)) (hx.2.2.1 lam))]
  exact actual_Lp_full_jump hp hq hmΩ hmf hZero hA hL hlam hMod hInput

theorem actual_Lp_principal_measurable {p:ℝ}(hp:1<p){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal (L^p)):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (P x)))∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x))):=by
  have hAE:=actual_signedTail_limits_ae_Lp hp hmΩ hmf hZero hA hL hMod hInput
  let g:ℕ→Vec (n+2)→ℂ:=fun m x=>angularTruncation Ω f (principalRadiusSequence m).1 (principalRadiusSequence m).2 x
  let P':Vec (n+2)→ℂ:=fun x=>limUnder atTop (fun m=>g m x)
  have hT:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (P' x))∧
      Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P' x)):=by
    filter_upwards [hAE] with x hx
    obtain ⟨hg,L0,Linf,h0,hInf⟩:=hx
    have hDouble:Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (L0-Linf)):=by
      apply ((h0.comp tendsto_fst).sub (hInf.comp tendsto_snd)).congr'
      filter_upwards [principalRadiusFilter_good] with p hp'
      exact angularSignedTail_sub_good hg hp'.1 hp'.2
    have hL:Tendsto (fun m=>g m x) atTop (𝓝 (L0-Linf)):=hDouble.comp principalRadiusSequence_tendsto
    rw [show P' x=L0-Linf from hL.limUnder_eq]
    refine ⟨hDouble,?_⟩
    apply (h0.sub tendsto_const_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr
    exact (actualAngularTail_limit_and_eq hg hInf hr).2.symm
  have hSeq:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>g m x) atTop (𝓝 (P' x)):=hT.mono (fun x hx=>hx.1.comp principalRadiusSequence_tendsto)
  have hP:AEMeasurable P' (volume:Measure (Vec (n+2))):=aemeasurable_of_tendsto_metrizable_ae'
    (fun m=>(angularTruncation_any_measurable hmΩ hmf _ _).aemeasurable) hSeq
  refine ⟨hP.mk P',hP.measurable_mk,?_,?_⟩
  · filter_upwards [hP.ae_eq_mk,hT] with x hx hy
    rw [←hx];exact hy.1
  · filter_upwards [hP.ae_eq_mk,hT] with x hx hy
    rw [←hx];exact hy.2
end
end R324
