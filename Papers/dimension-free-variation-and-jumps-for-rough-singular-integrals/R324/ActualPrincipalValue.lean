import R324.ActualContinuumMJV
import R324.ActualFiniteJumpCauchy
namespace R324
open MeasureTheory Set Filter Finset Complex Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {n:ℕ}

lemma fullVariation_finite_implies_jump_finite {E:Type*}[NormedAddCommGroup E](a:ℝ→E){q:ℝ}(hq:0<q)
    (h:allPositiveVariationSq a q≠⊤):
    ∀lam>0,allPositiveJumpCount a lam≠⊤:=by
  intro lam hlam
  let B:=allPositiveVariationSq a q
  let c:=ENNReal.ofReal (lam^q)
  have hc:0<c:=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hlam _)
  have hBound:allPositiveJumpCount a lam≤B^(q/2)/c:=by
    unfold allPositiveJumpCount
    apply iSup_le
    intro N
    apply iSup_le
    intro r
    have h1:(finiteVariationPower (fun i=>a (r.val i)) q)^(2/q)≤B:=
      le_iSup_of_le N (le_iSup (fun s:PositiveSample N=>(finiteVariationPower (fun i=>a (s.val i)) q)^(2/q)) r)
    have h2:=ENNReal.rpow_le_rpow h1 (show 0≤q/2 by positivity)
    rw [←ENNReal.rpow_mul,show 2/q*(q/2)=1 by field_simp,ENNReal.rpow_one] at h2
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl ENNReal.ofReal_ne_top)).2
    rw [mul_comm]
    exact (finiteJumpCount_variation_power hq hlam).trans h2
  exact ne_top_of_le_ne_top (ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) h) hc.ne') hBound

def principalRadiusFilter:Filter (ℝ×ℝ):=(𝓝[>] (0:ℝ)).prod atTop
def principalRadiusSequence (m:ℕ):ℝ×ℝ:=(1/((m:ℝ)+1),(m:ℝ)+1)
lemma principalRadiusSequence_tendsto:Tendsto principalRadiusSequence atTop principalRadiusFilter:=by
  have hL:Tendsto (fun m:ℕ=>1/((m:ℝ)+1)) atTop (𝓝[>] (0:ℝ)):=by
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun m=>by change 0<1/((m:ℝ)+1);positivity⟩
  have hR:Tendsto (fun m:ℕ=>(m:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact hL.prodMk hR
lemma principalRadiusFilter_good:∀ᶠp:ℝ×ℝ in principalRadiusFilter,0<p.1∧p.1≤p.2:=by
  have h1:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),0<r∧r<1:=by
    have h:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),r<1:=(nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0) (Iio_mem_nhds (by norm_num:0<(1:ℝ)))
    have hp:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),0<r:=self_mem_nhdsWithin
    exact hp.and h
  have h2:∀ᶠr:ℝ in atTop,1≤r:=eventually_ge_atTop 1
  have hg:(∀ᶠp:ℝ×ℝ in principalRadiusFilter,(0<p.1∧p.1<1)∧1≤p.2):=(tendsto_fst.eventually h1).and (tendsto_snd.eventually h2)
  exact hg.mono (fun p hp=>⟨hp.1.1,hp.1.2.le.trans hp.2⟩)

lemma actual_pointwise_principal_exists {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(hg:angularLocalGood Ω f x)
    {q:ℝ}(hq:0<q)(h:actualFullAngularVariationSq Ω f q x≠⊤):
    ∃L:ℂ,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 L):=by
  let a:=fun r=>angularSignedTail Ω f r x
  obtain ⟨L0,Linf,h0,hInf⟩:=actual_finite_jumps_limits a (fullVariation_finite_implies_jump_finite a hq h)
  refine ⟨L0-Linf,?_⟩
  have hT:Tendsto (fun p:ℝ×ℝ=>a p.1-a p.2) principalRadiusFilter (𝓝 (L0-Linf)):=
    (h0.comp tendsto_fst).sub (hInf.comp tendsto_snd)
  apply hT.congr'
  filter_upwards [principalRadiusFilter_good] with p hp
  exact angularSignedTail_sub_good hg hp.1 hp.2

/-- Actual pointwise full two-sided principal limit, all ε↓0 and R↑∞.
A measurable representative is chosen by the actual fixed-sequence
limit (which agrees with the full limit a.e.). -/
theorem actual_L2_principal_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (P x))):=by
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
  have hAE:∀ᵐx:Vec (n+2)∂volume,∃P:ℂ,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 P):=by
    filter_upwards [hg,hEq,ae_lt_top hMe hFin.ne] with x hx hX hF
    exact actual_pointwise_principal_exists hx (by norm_num:0<(3:ℝ)) (by rw [hX];exact hF.ne)
  let g:ℕ→Vec (n+2)→ℂ:=fun m x=>angularTruncation Ω f (principalRadiusSequence m).1 (principalRadiusSequence m).2 x
  let P':Vec (n+2)→ℂ:=fun x=>limUnder atTop (fun m=>g m x)
  have hT:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (P' x)):=by
    filter_upwards [hAE] with x hx
    obtain ⟨p,hp⟩:=hx
    have hL:Tendsto (fun m=>g m x) atTop (𝓝 p):=hp.comp principalRadiusSequence_tendsto
    rw [show P' x=p from hL.limUnder_eq]
    exact hp
  have hSeq:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>g m x) atTop (𝓝 (P' x)):=hT.mono (fun x hx=>hx.comp principalRadiusSequence_tendsto)
  have hP:AEMeasurable P' (volume:Measure (Vec (n+2))):=aemeasurable_of_tendsto_metrizable_ae'
    (fun m=>(angularTruncation_any_measurable hmΩ hmf _ _).aemeasurable) hSeq
  refine ⟨hP.mk P',hP.measurable_mk,?_⟩
  filter_upwards [hP.ae_eq_mk,hT] with x hx hy
  rw [←hx]
  exact hy

end
end R324
