import R17.GeneralCountableExhaustion
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 3200000
theorem general_actual_global_BV_measurable (n:ℕ) (hd:2≤n+1) {B0 ρ δ:ℝ}
    (hB0:0≤B0)(hρ:0<ρ)(hδ:0<δ) {I0:Type*} [Nonempty I0]
    (F:I0→GeneralPair (n+1) B0 ρ δ)
    {J:Set ℝ}(hJn:J.Nonempty)(hJp:∀r∈J,0<r)(hJc:OrdConnected J)
    {C:ℝ}(hC:0<C)
    (hSmooth:∀ {I':Type} [Fintype I'] [Nonempty I'] [DecidableEq I']
      (F':I'→GeneralPair (n+1) B0 ρ δ) (f:X (n+1)→ℝ),ContDiff ℝ 1 f→HasCompactSupport f→
      ∀a b:ℝ,0<a→a≤b→
      (∫x,‖gradient (generalFiniteBand F' f (Set.Icc a b)) x‖ ∂volume)≤C*(∫x,‖gradient f x‖ ∂volume))
    {g:X (n+1)→ℝ}(hm:Measurable g)(hg:Integrable g volume)
    (G:R136.PolarGradient univ g):
    LocallyIntegrable (generalBand F g J) volume ∧
    ∃ K:R136.PolarGradient univ (generalBand F g J),
      K.mass univ≤ENNReal.ofReal (3*((n+1:ℕ):ℝ)*C)*G.mass univ:=by
  let d:=n+1
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ.le hJn
  have hCont(p:GeneralParameter F J):Continuous (fun x=>generalParameterValue F g x p):=
    (kernelAvg_continuous_BV (F p.i).κ hg G (hJp p.r p.hr)).comp (continuous_id.sub continuous_const)
  obtain ⟨s,hs⟩:=countable_strict_receiver (fun p:GeneralParameter F J=>fun x=>generalParameterValue F g x p) hCont
  let U:=generalBand F g J
  let V0:=maxReal 1 (fun y=>|g y|)
  let ratio:=generalKernelBallRatio d B0
  let Vabs:=fun x=>ratio*V0 x
  have hratio:0≤ratio:=generalKernelBallRatio_nonneg hB0
  obtain ⟨Gabs,_⟩:=R136.actualBV_absolute_polar_budget hg.locallyIntegrable G
  have hV0Loc:LocallyIntegrable V0 volume:=actual_BV_max_locallyIntegrable hd hm.abs hg.abs (fun _=>abs_nonneg _) Gabs (by norm_num)
  have hVabsLoc:LocallyIntegrable Vabs volume:=hV0Loc.smul ratio
  let lo:=prefixLo s
  let hi:=prefixHi s
  let rate:=fun k:ℕ=>B0/(lo k)^d
  have hlo(k:ℕ):0<lo k:=hJp _ (prefixLo_mem s k)
  have hRate(k:ℕ):0≤rate k:=div_nonneg hB0 (pow_nonneg (hlo k).le _)
  let epsBase:=fun n:ℕ=>1/((n:ℝ)+1)
  have hδ(n:ℕ):0<epsBase n:=by unfold epsBase;positivity
  have hδ1(n:ℕ):epsBase n≤1:=by
    unfold epsBase
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num:0<(1:ℝ))
      (show (1:ℝ)≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hδT:Tendsto epsBase atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let ε:=fun n=>min (epsBase n) (epsBase n/(1+rate n))
  have hε(n:ℕ):0<ε n:=lt_min_iff.mpr ⟨hδ n,div_pos (hδ n) (by linarith [hRate n])⟩
  have hεT:Tendsto ε atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun n=>(hε n).le) (fun _=>min_le_left _ _)
  choose f hfs hfK hfE hfD using (fun n=>actual_signed_BV_smooth_compact_approx hg G (hε n))
  have hfi(n:ℕ):Integrable (f n) volume:=(hfs n).continuous.integrable_of_hasCompactSupport (hfK n)
  let B:=fun k=>generalFiniteBand (prefixFamily s k) (f k) (Set.Icc (lo k) (hi k))
  let V:=fun k=>prefixBand s g k
  have hBL(k:ℕ):∃ K:ℝ≥0,LipschitzWith K (B k):=by
    obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport (hfK k) (hfs k) (by norm_num)
    exact ⟨K,generalFiniteBand_lipschitz (prefixFamily s k) hρ.le hK isCompact_Icc ⟨_,le_rfl,prefixLo_le_hi s k⟩⟩
  choose KB hKB using hBL
  have hBC(k:ℕ):HasCompactSupport (B k):=
    generalFiniteBand_compactSupport (prefixFamily s k) hρ.le (hfs k).continuous (hfK k) isCompact_Icc
      ⟨_,le_rfl,prefixLo_le_hi s k⟩ ((hlo k).trans_le (prefixLo_le_hi s k))
      (fun r hr=>⟨(hlo k).trans_le hr.1,hr.2⟩)
  have hBE(k:ℕ):(∫x,‖gradient (B k) x‖ ∂volume)≤C*((G.mass univ).toReal+ε k):=
    (hSmooth (prefixFamily s k) (f k) (hfs k) (hfK k) (lo k) (hi k) (hlo k) (prefixLo_le_hi s k)).trans
      (mul_le_mul_of_nonneg_left (hfD k) hC.le)
  have hBV(k:ℕ)(x:X d):|B k x-V k x|≤epsBase k:=by
    have H:=generalBand_L1_bound (prefixFamily s k) hρ.le (hfi k) hg (hlo k)
      (J:=Set.Icc (lo k) (hi k)) (fun r hr=>hr.1) ⟨_,le_rfl,prefixLo_le_hi s k⟩ x
    rw [generalBand_eq_finite (prefixFamily s k) hρ.le (hfs k).continuous isCompact_Icc ⟨_,le_rfl,prefixLo_le_hi s k⟩] at H
    change |B k x-V k x|≤rate k*(∫y,|f k y-g y| ∂volume) at H
    refine H.trans ((mul_le_mul_of_nonneg_left (hfE k).le (hRate k)).trans ?_)
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (hRate k)).trans ?_
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by linarith [hRate k] : 0<1+rate k)).mpr
    nlinarith [hδ k]
  have hFinite:∀ᵐ x ∂volume,R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤:=
    R136.apertureMax_ae_finite (by omega) (by norm_num : (0:ℝ)≤1) _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg.abs (Eventually.of_forall fun _=>abs_nonneg _)]
      exact ENNReal.ofReal_ne_top)
  have hAe:∀ᵐ x ∂volume,Tendsto (fun n=>B n x) atTop (𝓝 (U x)):=by
    filter_upwards [hFinite] with x hx
    have hDiff:Tendsto (fun n=>B n x-V n x) atTop (𝓝 0):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero,Real.norm_eq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun _=>abs_nonneg _) (fun n=>hBV n x)
    have H:=hDiff.add (prefixBand_tendsto s hρ.le hJn hJc hJp hg hs x hx)
    rw [zero_add] at H
    exact H.congr (fun n=>sub_add_cancel _ _)
  have hUm:AEStronglyMeasurable U volume:=aestronglyMeasurable_of_tendsto_ae atTop
    (fun n=>(hKB n).continuous.aestronglyMeasurable) hAe
  have hUloc:LocallyIntegrable U volume:=hVabsLoc.mono hUm (by
    filter_upwards [hFinite] with x hx
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (show 0≤Vabs x from mul_nonneg hratio ENNReal.toReal_nonneg)]
    exact generalBand_abs_le_max F hρ.le hg hJp hJn x hx)
  have hDom(n:ℕ):∀ᵐ x ∂volume,‖B n x‖≤Vabs x+1:=by
    filter_upwards [hFinite] with x hx
    have H:=generalBand_abs_le_max (prefixFamily s n) hρ.le hg (J:=Set.Icc (lo n) (hi n)) (fun r hr=> (hlo n).trans_le hr.1) ⟨_,le_rfl,prefixLo_le_hi s n⟩ x hx
    change |V n x|≤Vabs x at H
    rw [Real.norm_eq_abs]
    calc
      |B n x|=|(B n x-V n x)+V n x|:=by rw [sub_add_cancel]
      _≤|B n x-V n x|+|V n x|:=abs_add_le _ _
      _≤Vabs x+1:=by linarith [hBV n x,hδ1 n]
  have hTestConv(φ:X d→ℝ)(hφ:ContDiff ℝ 1 φ)(hK:HasCompactSupport φ)(v:X d):
      Tendsto (fun n=>∫x,B n x*fderiv ℝ φ x v ∂volume) atTop
      (𝓝 (∫x,U x*fderiv ℝ φ x v ∂volume)):=by
    have hDomI:Integrable (fun x=>‖(Vabs x+1)*fderiv ℝ φ x v‖) volume:=
      (R136.local_test_product_integrable (hVabsLoc.add (locallyIntegrable_const 1)) φ hφ hK v).norm
    have hMeas(n:ℕ):AEStronglyMeasurable (fun x=>B n x*fderiv ℝ φ x v) volume:=
      ((hKB n).continuous.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)).aestronglyMeasurable
    have hD(n:ℕ):∀ᵐ x ∂volume,‖B n x*fderiv ℝ φ x v‖≤‖(Vabs x+1)*fderiv ℝ φ x v‖:=by
      filter_upwards [hDom n] with x hx
      have hUx:0≤Vabs x:=mul_nonneg hratio ENNReal.toReal_nonneg
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (add_nonneg hUx (by norm_num:0≤(1:ℝ)))]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hLim:∀ᵐ x ∂volume,Tendsto (fun n=>B n x*fderiv ℝ φ x v) atTop (𝓝 (U x*fderiv ℝ φ x v)):=by
      filter_upwards [hAe] with x hx
      exact hx.mul_const _
    exact tendsto_integral_of_dominated_convergence _ hMeas hDomI hD hLim
  let C₀:=C*(G.mass univ).toReal
  obtain ⟨K,hK⟩:=R136.actualGradient_of_sup_actions U hUloc (fun _=>C₀)
    (fun _=>mul_nonneg hC.le ENNReal.toReal_nonneg) (by
      intro i φ L hL hbound
      let v:=EuclideanSpace.single i (1:ℝ)
      have hv:‖v‖=1:=by simp [v]
      change ‖-(∫x,U x*fderiv ℝ φ.1 x v)‖≤C₀*L
      rw [norm_neg]
      have hT: Tendsto (fun n=>‖∫x,B n x*fderiv ℝ φ.1 x v‖) atTop (𝓝 ‖∫x,U x*fderiv ℝ φ.1 x v‖):=
        (hTestConv φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 v).norm
      have hT':Tendsto (fun n=>L*C*((G.mass univ).toReal+ε n)) atTop (𝓝 (C₀*L)):=by
        have H:=((tendsto_const_nhds (x:=(G.mass univ).toReal)).add hεT).const_mul (L*C)
        simpa only [add_zero,C₀,mul_assoc,mul_left_comm,mul_comm] using H
      apply le_of_tendsto_of_tendsto' hT hT'
      intro n
      have H:=compact_lipschitz_test_gradient_bound (hKB n) (hBC n) φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 hL hbound v
      rw [hv,mul_one] at H
      exact H.trans ((mul_le_mul_of_nonneg_left (hBE n) hL).trans_eq (by ring)))
  refine ⟨hUloc,K,hK.trans_eq ?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
  unfold C₀
  rw [show (d:ℝ)*(3*(C*(G.mass univ).toReal))=3*(d:ℝ)*C*(G.mass univ).toReal by ring,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal G.finite.ne]




end
end R17
