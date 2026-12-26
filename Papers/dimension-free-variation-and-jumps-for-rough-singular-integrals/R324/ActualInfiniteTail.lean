import R324.ActualPrincipalValueStrong
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {n:ℕ}

def actualAngularTail (Ω f:Vec (n+2)→ℂ)(r:ℝ)(x:Vec (n+2)):ℂ:=
  limUnder atTop (fun R:ℝ=>angularTruncation Ω f r R x)

lemma actualAngularTail_limit_and_eq {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}
    (hg:angularLocalGood Ω f x){Linf:ℂ}(hInf:Tendsto (fun r=>angularSignedTail Ω f r x) atTop (𝓝 Linf))
    {r:ℝ}(hr:0<r):
    Tendsto (fun R=>angularTruncation Ω f r R x) atTop (𝓝 (angularSignedTail Ω f r x-Linf))∧
      actualAngularTail Ω f r x=angularSignedTail Ω f r x-Linf:=by
  have h:Tendsto (fun R=>angularTruncation Ω f r R x) atTop (𝓝 (angularSignedTail Ω f r x-Linf)):=by
    apply (tendsto_const_nhds.sub hInf).congr'
    filter_upwards [eventually_ge_atTop r] with R hR
    exact angularSignedTail_sub_good hg hr hR
  exact ⟨h,h.limUnder_eq⟩

lemma actualAngularTail_fullVariation_eq {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}
    (hg:angularLocalGood Ω f x){Linf:ℂ}(hInf:Tendsto (fun r=>angularSignedTail Ω f r x) atTop (𝓝 Linf))(q:ℝ):
    allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q=actualFullAngularVariationSq Ω f q x:=by
  unfold allPositiveVariationSq actualFullAngularVariationSq
  unfold allPositiveVariationSq
  congr 1
  funext N
  congr 1
  funext r
  rw [finiteVariationPower_congr_differences _ (fun i=>angularSignedTail Ω f (r.val i) x) q]
  intro i j hij
  change ‖actualAngularTail Ω f (r.val j) x-actualAngularTail Ω f (r.val i) x‖=_
  rw [(actualAngularTail_limit_and_eq hg hInf (r.prop.2 i)).2,(actualAngularTail_limit_and_eq hg hInf (r.prop.2 j)).2]
  congr 1
  ring

lemma actualAngularTail_fullJump_eq {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}
    (hg:angularLocalGood Ω f x){Linf:ℂ}(hInf:Tendsto (fun r=>angularSignedTail Ω f r x) atTop (𝓝 Linf))(lam:ℝ):
    allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam=actualFullAngularJumpCount Ω f lam x:=by
  unfold allPositiveJumpCount actualFullAngularJumpCount
  unfold allPositiveJumpCount
  congr 1
  funext N
  congr 1
  funext r
  rw [finiteJumpCount_congr_differences _ (fun i=>angularSignedTail Ω f (r.val i) x) lam]
  intro i j hij
  change ‖actualAngularTail Ω f (r.val j) x-actualAngularTail Ω f (r.val i) x‖=_
  rw [(actualAngularTail_limit_and_eq hg hInf (r.prop.2 i)).2,(actualAngularTail_limit_and_eq hg hInf (r.prop.2 j)).2]
  congr 1
  ring

lemma actual_signedTail_limits_ae {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    ∀ᵐx:Vec (n+2)∂volume,angularLocalGood Ω f x∧
      ∃L0 Linf:ℂ,Tendsto (fun r=>angularSignedTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 L0)∧
        Tendsto (fun r=>angularSignedTail Ω f r x) atTop (𝓝 Linf):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hg:=actual_angularLocalGood_ae hmΩ hΩ hmf (hInput.trans_lt ENNReal.ofReal_lt_top)
  let F:Vec (n+2)→ℝ≥0∞:=fun x=>⨆m,gridVariationSq (fun r=>angularSignedTail Ω f r x) 3 m
  have hMe:Measurable F:=Measurable.iSup (fun m=>(finiteVariationPower_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _).pow_const _)
  have hEq:∀ᵐx:Vec (n+2)∂volume,actualFullAngularVariationSq Ω f 3 x=F x:=hg.mono (fun x hx=>
    allPositiveVariationSq_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) (by norm_num:0<(3:ℝ)))
  have hFin:(∫⁻x,F x)<⊤:=by
    rw [←lintegral_congr_ae hEq]
    exact (actual_L2_full_variation (by norm_num:2<(3:ℝ)) hmΩ hmf hZero hA hL hMod hInput).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [hg,hEq,ae_lt_top hMe hFin.ne] with x hx hX hF
  exact ⟨hx,actual_finite_jumps_limits _ (fullVariation_finite_implies_jump_finite _ (by norm_num:0<(3:ℝ)) (by change actualFullAngularVariationSq Ω f 3 x≠⊤;rw [hX];exact hF.ne))⟩

/-- Literal infinite outer-tail interpretation in the source. All
epsilon>0 simultaneously, and its path differs from the normalized
primitive by one constant, so all disjoint-list variations/jumps are
exactly preserved. -/
theorem actual_L2_infinite_tail_path {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    ∀ᵐx:Vec (n+2)∂volume,
      (∀r>0,Tendsto (fun R=>angularTruncation Ω f r R x) atTop (𝓝 (actualAngularTail Ω f r x)))∧
      (∀q:ℝ,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q=actualFullAngularVariationSq Ω f q x)∧
      (∀lam:ℝ,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam=actualFullAngularJumpCount Ω f lam x)∧
      ∃P:ℂ,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 P):=by
  filter_upwards [actual_signedTail_limits_ae hmΩ hmf hZero hA hL hMod hInput] with x hx
  obtain ⟨hg,L0,Linf,h0,hInf⟩:=hx
  refine ⟨?_,fun q=>actualAngularTail_fullVariation_eq hg hInf q,fun lam=>actualAngularTail_fullJump_eq hg hInf lam,L0-Linf,?_⟩
  · intro r hr
    rw [(actualAngularTail_limit_and_eq hg hInf hr).2]
    exact (actualAngularTail_limit_and_eq hg hInf hr).1
  · apply (h0.sub tendsto_const_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr
    exact (actualAngularTail_limit_and_eq hg hInf hr).2.symm

theorem actual_L2_tail_variation {q:ℝ}(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)≤ENNReal.ofReal ((4*planarVariationC2 q*A*L)^2):=by
  rw [lintegral_congr_ae ((actual_L2_infinite_tail_path hmΩ hmf hZero hA hL hMod hInput).mono fun x hx=>hx.2.1 q)]
  exact actual_L2_full_variation hq hmΩ hmf hZero hA hL hMod hInput

theorem actual_L2_tail_jump {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) (4*lam))≤ENNReal.ofReal ((4*planarJumpC2*A*L/lam)^2)*geometricJumpFactor 1 1:=by
  rw [lintegral_congr_ae ((actual_L2_infinite_tail_path hmΩ hmf hZero hA hL hMod hInput).mono fun x hx=>hx.2.2.1 (4*lam))]
  exact actual_L2_full_jump hmΩ hmf hZero hA hL hlam hMod hInput

/-- The source's one-sided epsilon→0 limit after the genuine infinite
outer tail exists, with the same P as the two-sided strong limit. -/
theorem actual_L2_source_principal {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^2))≤ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2))∧
      Tendsto (fun p:ℝ×ℝ=>∫⁻x,ENNReal.ofReal (‖angularTruncation Ω f p.1 p.2 x-P x‖^2)) principalRadiusFilter (𝓝 0):=by
  obtain ⟨P,hP,hPae,hB,hStrong⟩:=actual_L2_principal_value_strong hmΩ hmf hZero hA hL hMod hInput
  refine ⟨P,hP,?_ ,hB,hStrong⟩
  filter_upwards [hPae,actual_signedTail_limits_ae hmΩ hmf hZero hA hL hMod hInput] with x hPx hx
  obtain ⟨hg,L0,Linf,h0,hInf⟩:=hx
  have hDouble:Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (L0-Linf)):=by
    apply ((h0.comp tendsto_fst).sub (hInf.comp tendsto_snd)).congr'
    filter_upwards [principalRadiusFilter_good] with p hp
    exact angularSignedTail_sub_good hg hp.1 hp.2
  have he:P x=L0-Linf:=tendsto_nhds_unique (hPx.comp principalRadiusSequence_tendsto) (hDouble.comp principalRadiusSequence_tendsto)
  rw [he]
  apply (h0.sub tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr
  exact (actualAngularTail_limit_and_eq hg hInf hr).2.symm
end
end R324
