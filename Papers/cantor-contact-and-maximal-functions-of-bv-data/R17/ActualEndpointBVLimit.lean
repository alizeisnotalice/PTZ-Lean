import R17.BVActualSobolevMax
import R17.ActualBandLimitGeometry
import R136.BVGradientFromSup
import R17.CompactBands
import R136.ActualContinuousContact
import R136.BVActualDiffuse
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual compact Lipschitz distributional test is bounded by its true
total pointwise gradient integral, even at nonsmooth maxima. -/
theorem compact_lipschitz_test_gradient_bound {f:X d→ℝ}{K:ℝ≥0}
    (hf:LipschitzWith K f)(hF:HasCompactSupport f)
    (φ:X d→ℝ)(hφ:ContDiff ℝ 1 φ)(hK:HasCompactSupport φ)
    {B:ℝ}(hB:0≤B)(hb:∀x,|φ x|≤B)(v:X d):
    ‖∫x,f x*fderiv ℝ φ x v ∂volume‖≤B*‖v‖*(∫x,‖gradient f x‖ ∂volume):=by
  obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by norm_num)
  obtain ⟨M,hM⟩:=hF.exists_bound_of_continuous hf.continuous
  let M':ℝ≥0:=⟨max M 0,le_max_right _ _⟩
  let B':ℝ≥0:=⟨B,hB⟩
  have hM':∀x,‖f x‖≤M':=fun x=>(hM x).trans (le_max_left _ _)
  have hB':∀x,‖φ x‖≤B':=fun x=>by simpa [B',Real.norm_eq_abs] using hb x
  rw [lipschitz_product_IBP hf hL hM' hB' hK v,norm_neg,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI:Integrable (fun x=>φ x*fderiv ℝ f x v) volume:=
    (lipschitz_compact_direction_integrable hf hF v).bdd_mul hφ.continuous.aestronglyMeasurable
      ⟨B,fun x=>by simpa [Real.norm_eq_abs] using hb x⟩
  apply integral_mono hI.norm ((lipschitz_compact_gradient_norm_integrable hf hF).const_mul (B*‖v‖))
  intro x
  change ‖φ x*fderiv ℝ f x v‖≤B*‖v‖*‖gradient f x‖
  rw [norm_mul,Real.norm_eq_abs (φ x),gradient_norm_eq]
  have H:‖fderiv ℝ f x v‖≤‖fderiv ℝ f x‖*‖v‖:=(fderiv ℝ f x).le_opNorm v
  exact (mul_le_mul (hb x) H (norm_nonneg _) hB).trans_eq (by ring)

/-- The literal smooth compact dyadic-band premise of the source's
finite multiscale theorem. This is not a BV conclusion or axiom:
the separately verified smooth proof supplies this proposition. -/
def SmoothDyadicBandVariation (d:ℕ) (α C:ℝ):Prop:=
  ∀g:X d→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→∀N:ℕ,
    (∫x,‖gradient (signedBand (actualExhaustBand N) α g) x‖ ∂volume)
      ≤C*(∫x,‖gradient g x‖ ∂volume)

/-- Actual continuum all-radius maximal output for measurable
nonnegative BV data, derived from literal smooth multiscale bound.
The only loss 3d comes from the already-proved scalar Riesz–Markov
receiver converting bounded coordinate actions into a polar gradient. -/
theorem actual_endpoint_from_smooth_measurable (hd:2≤d) {α C:ℝ}(hα:0≤α)(hC:0<C)
    (hSmooth:SmoothDyadicBandVariation d α C)
    {g:X d→ℝ}(hm:Measurable g)(hg:Integrable g volume)(hN:∀x,0≤g x)
    (G:R136.PolarGradient univ g):
    LocallyIntegrable (maxReal α g) volume ∧
    ∃ K:R136.PolarGradient univ (maxReal α g),
      K.mass univ≤ENNReal.ofReal (3*(d:ℝ)*C)*G.mass univ:=by
  let U:=maxReal α g
  have hUloc:LocallyIntegrable U volume:=actual_BV_max_locallyIntegrable hd hm hg hN G hα
  let δ:=fun n:ℕ=>1/((n:ℝ)+1)
  have hδ(n:ℕ):0<δ n:=by unfold δ;positivity
  have hδ1(n:ℕ):δ n≤1:=by
    unfold δ
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num:0<(1:ℝ))
      (show (1:ℝ)≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hδT:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let ε:=fun n=>min (δ n) (exhaustBallVol d n*δ n)
  have hε(n:ℕ):0<ε n:=lt_min_iff.mpr ⟨hδ n,mul_pos (exhaustBallVol_pos d n) (hδ n)⟩
  have hεT:Tendsto ε atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun n=>(hε n).le) (fun _=>min_le_left _ _)
  choose f hfs hfK hfN hfE hfD using (fun n=>actual_BV_smooth_compact_approx hg hN G (hε n))
  have hfi(n:ℕ):Integrable (f n) volume:=(hfs n).continuous.integrable_of_hasCompactSupport (hfK n)
  let B:=fun n=>signedBand (actualExhaustBand n) α (f n)
  let V:=fun n=>signedBand (actualExhaustBand n) α g
  have hBL(n:ℕ):∃ K:ℝ≥0,LipschitzWith K (B n):=by
    obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport (hfK n) (hfs n) (by norm_num)
    exact ⟨K,signedBand_lipschitz hK isCompact_Icc (actualExhaust_nonempty n) hα⟩
  choose KB hKB using hBL
  have hBC(n:ℕ):HasCompactSupport (B n):=by
    apply signedBand_compactSupport (hfs n).continuous (hfK n) (actualExhaust_nonempty n) hα
      (show 0≤(2:ℝ)^(n+1) by positivity)
    intro r hr
    exact ⟨(actualExhaust_lo_pos n).le.trans hr.1,hr.2⟩
  have hBE(n:ℕ):(∫x,‖gradient (B n) x‖ ∂volume)≤C*((G.mass univ).toReal+ε n):=
    (hSmooth (f n) (hfs n) (hfK n) n).trans (mul_le_mul_of_nonneg_left (hfD n) hC.le)
  have hBV(n:ℕ)(x:X d):|B n x-V n x|≤δ n:=by
    have H:=actual_signedBand_L1_bound (hfi n) hg (actualExhaust_lo_pos n)
      (J:=actualExhaustBand n) (fun _ h=>h.1) (actualExhaust_nonempty n) hα x
    change |B n x-V n x|≤(∫y,|f n y-g y| ∂volume)/exhaustBallVol d n at H
    refine H.trans ?_
    apply (div_le_iff₀ (exhaustBallVol_pos d n)).mpr
    exact (hfE n).le.trans ((min_le_right _ _).trans_eq (mul_comm _ _))
  have hFinite:∀ᵐ x ∂volume,R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    R136.apertureMax_ae_finite (by omega) hα _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hN)]
      exact ENNReal.ofReal_ne_top)
  have hAe:∀ᵐ x ∂volume,Tendsto (fun n=>B n x) atTop (𝓝 (U x)):=by
    filter_upwards [hFinite] with x hx
    have hDiff:Tendsto (fun n=>B n x-V n x) atTop (𝓝 0):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero,Real.norm_eq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun _=>abs_nonneg _) (fun n=>hBV n x)
    have H:=hDiff.add (actual_exhaustBand_tendsto hg hN hα x hx)
    rw [zero_add] at H
    exact H.congr (fun n=>sub_add_cancel _ _)
  have hDom(n:ℕ):∀ᵐ x ∂volume,0≤B n x∧B n x≤U x+1:=by
    filter_upwards [hFinite] with x hx
    have H:=actual_exhaustBand_le_max hg hN hα x hx n
    exact ⟨actual_exhaustBand_nonneg (hfi n) (hfN n) hα n x,by linarith [le_abs_self (B n x-V n x),hBV n x,hδ1 n]⟩
  have hTestConv(φ:X d→ℝ)(hφ:ContDiff ℝ 1 φ)(hK:HasCompactSupport φ)(v:X d):
      Tendsto (fun n=>∫x,B n x*fderiv ℝ φ x v ∂volume) atTop
      (𝓝 (∫x,U x*fderiv ℝ φ x v ∂volume)):=by
    have hDomI:Integrable (fun x=>‖(U x+1)*fderiv ℝ φ x v‖) volume:=
      (R136.local_test_product_integrable (hUloc.add (locallyIntegrable_const 1)) φ hφ hK v).norm
    have hMeas(n:ℕ):AEStronglyMeasurable (fun x=>B n x*fderiv ℝ φ x v) volume:=
      ((hKB n).continuous.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)).aestronglyMeasurable
    have hD(n:ℕ):∀ᵐ x ∂volume,‖B n x*fderiv ℝ φ x v‖≤‖(U x+1)*fderiv ℝ φ x v‖:=by
      filter_upwards [hDom n] with x hx
      have hUx:0≤U x:=ENNReal.toReal_nonneg
      simp only [norm_mul,Real.norm_of_nonneg hx.1,Real.norm_of_nonneg (add_nonneg hUx (by norm_num:0≤(1:ℝ)))]
      exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)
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

/-- Removes the measurable-representative restriction. All actual
integrable nonnegative BV data and true all-radius suprema are kept. -/
theorem actual_endpoint_from_smooth (hd:2≤d) {α C:ℝ}(hα:0≤α)(hC:0<C)
    (hSmooth:SmoothDyadicBandVariation d α C)
    (g:X d→ℝ)(hg:Integrable g volume)(G:R136.PolarGradient univ g)(hN:∀x,0≤g x):
    LocallyIntegrable (maxReal α g) volume ∧
    ∃ K:R136.PolarGradient univ (maxReal α g),
      K.mass univ≤ENNReal.ofReal (3*(d:ℝ)*C)*G.mass univ:=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (X d))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hN y)]
  have hi':Integrable g' volume:=hg.congr he
  have h:=R136.posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:maxReal α g=maxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun h x)
  have H:=actual_endpoint_from_smooth_measurable hd hα hC hSmooth hm' hi' (fun _=>abs_nonneg _)
    (R136.polarGradient_ae_congr G he)
  rw [hU]
  exact H

/-- Uniform quantified actual positive-aperture result once the actual
smooth theorem has supplied a constant uniform over [a,A]. -/
theorem actual_positive_aperture_BV_after_smooth (hd:2≤d)(a A:ℝ)(ha:0<a)(hA:a≤A)
    (hSmooth:∃ C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤A→SmoothDyadicBandVariation d α C):
    ∃ C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤A→∀u:X d→ℝ,Integrable u volume→
      ∀Gu:R136.PolarGradient univ u,(∀x,0≤u x)→
      let U:=fun x=>(R136.posMax α (fun y=>ENNReal.ofReal (u y)) x).toReal
      LocallyIntegrable U volume ∧ ∃ GU:R136.PolarGradient univ U,
        GU.mass univ≤ENNReal.ofReal C*Gu.mass univ:=by
  obtain ⟨C,hC,hB⟩:=hSmooth
  refine ⟨3*(d:ℝ)*C,by positivity,?_⟩
  intro α haa hAA u hu Gu hN
  exact actual_endpoint_from_smooth hd (ha.le.trans haa) hC (hB α haa hAA) u hu Gu hN

end
end R17
