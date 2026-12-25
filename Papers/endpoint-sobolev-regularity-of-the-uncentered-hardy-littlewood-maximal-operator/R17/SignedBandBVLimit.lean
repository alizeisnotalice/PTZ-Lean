import R17.SignedBandExhaustion
import R17.BVSignedCompactApprox
import R17.ActualEndpointBVLimit
import R136.BVAbsoluteValueBudget
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Signed continuum band variation from a verified family of true smooth
compact bands, allowing an arbitrarily small positive lower radius. -/
theorem actual_signed_interval_from_smooth_measurable (hd:2≤d) {α C:ℝ}(hα:0≤α)(hC:0<C)
    {I:Set ℝ}(hI:∀r∈I,0<r)(J:ℕ→Set ℝ)(hJc:∀n,IsCompact (J n))
    (hJn:∀n,(J n).Nonempty)(hJm:Monotone J)(hJI:∀n,J n⊆I)(hCover:I⊆⋃n,J n)
    (ρ:ℕ→ℝ)(hρ:∀n,0<ρ n)(hρJ:∀n r,r∈J n→ρ n≤r)
    (hSmooth:∀g:X d→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→∀N:ℕ,
      (∫x,‖gradient (signedBand (J N) α g) x‖ ∂volume)≤C*(∫x,‖gradient g x‖ ∂volume))
    {g:X d→ℝ}(hm:Measurable g)(hg:Integrable g volume)
    (G:R136.PolarGradient univ g):
    LocallyIntegrable (signedBand I α g) volume ∧
    ∃ K:R136.PolarGradient univ (signedBand I α g),
      K.mass univ≤ENNReal.ofReal (3*(d:ℝ)*C)*G.mass univ:=by
  let U:=signedBand I α g
  let Vabs:=maxReal α (fun y=>|g y|)
  obtain ⟨Gabs,_⟩:=R136.actualBV_absolute_polar_budget hg.locallyIntegrable G
  have hVabsLoc:LocallyIntegrable Vabs volume:=actual_BV_max_locallyIntegrable hd hm.abs hg.abs (fun _=>abs_nonneg _) Gabs hα
  let ballVol:=fun n=>(volume (ball (0:X d) (ρ n))).toReal
  have hVol(n:ℕ):0<ballVol n:=ENNReal.toReal_pos (measure_ball_pos volume _ (hρ n)).ne' measure_ball_lt_top.ne
  let δ:=fun n:ℕ=>1/((n:ℝ)+1)
  have hδ(n:ℕ):0<δ n:=by unfold δ;positivity
  have hδ1(n:ℕ):δ n≤1:=by
    unfold δ
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num:0<(1:ℝ))
      (show (1:ℝ)≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hδT:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let ε:=fun n=>min (δ n) (ballVol n*δ n)
  have hε(n:ℕ):0<ε n:=lt_min_iff.mpr ⟨hδ n,mul_pos (hVol n) (hδ n)⟩
  have hεT:Tendsto ε atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun n=>(hε n).le) (fun _=>min_le_left _ _)
  choose f hfs hfK hfE hfD using (fun n=>actual_signed_BV_smooth_compact_approx hg G (hε n))
  have hfi(n:ℕ):Integrable (f n) volume:=(hfs n).continuous.integrable_of_hasCompactSupport (hfK n)
  let B:=fun n=>signedBand (J n) α (f n)
  let V:=fun n=>signedBand (J n) α g
  have hBL(n:ℕ):∃ K:ℝ≥0,LipschitzWith K (B n):=by
    obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport (hfK n) (hfs n) (by norm_num)
    exact ⟨K,signedBand_lipschitz hK (hJc n) (hJn n) hα⟩
  choose KB hKB using hBL
  have hBC(n:ℕ):HasCompactSupport (B n):=by
    obtain ⟨hi,hhi⟩:BddAbove (J n):=(hJc n).bddAbove
    obtain ⟨r,hr⟩:=hJn n
    have hip:0≤hi:=((hρ n).le.trans (hρJ n r hr)).trans (hhi hr)
    apply signedBand_compactSupport (hfs n).continuous (hfK n) (hJn n) hα hip
    intro r hr
    exact ⟨(hρ n).le.trans (hρJ n r hr),hhi hr⟩
  have hBE(n:ℕ):(∫x,‖gradient (B n) x‖ ∂volume)≤C*((G.mass univ).toReal+ε n):=
    (hSmooth (f n) (hfs n) (hfK n) n).trans (mul_le_mul_of_nonneg_left (hfD n) hC.le)
  have hBV(n:ℕ)(x:X d):|B n x-V n x|≤δ n:=by
    have H:=actual_signedBand_L1_bound (hfi n) hg (hρ n)
      (J:=J n) (hρJ n) (hJn n) hα x
    change |B n x-V n x|≤(∫y,|f n y-g y| ∂volume)/ballVol n at H
    refine H.trans ?_
    apply (div_le_iff₀ (hVol n)).mpr
    exact (hfE n).le.trans ((min_le_right _ _).trans_eq (mul_comm _ _))
  have hFinite:∀ᵐ x ∂volume,R136.posMax α (fun y=>ENNReal.ofReal |g y|) x≠⊤:=
    R136.apertureMax_ae_finite (by omega) hα _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg.abs (Eventually.of_forall fun _=>abs_nonneg _)]
      exact ENNReal.ofReal_ne_top)
  have hAe:∀ᵐ x ∂volume,Tendsto (fun n=>B n x) atTop (𝓝 (U x)):=by
    filter_upwards [hFinite] with x hx
    have hDiff:Tendsto (fun n=>B n x-V n x) atTop (𝓝 0):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero,Real.norm_eq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun _=>abs_nonneg _) (fun n=>hBV n x)
    have H:=hDiff.add (signedBand_exhaustion_tendsto hg hI J hJn hJm hJI hCover hα x hx)
    rw [zero_add] at H
    exact H.congr (fun n=>sub_add_cancel _ _)
  have hUm:AEStronglyMeasurable U volume:=aestronglyMeasurable_of_tendsto_ae atTop
    (fun n=>(hKB n).continuous.aestronglyMeasurable) hAe
  have hUloc:LocallyIntegrable U volume:=hVabsLoc.mono hUm (by
    filter_upwards [hFinite] with x hx
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (show 0≤Vabs x from ENNReal.toReal_nonneg)]
    exact signedBand_abs_le_max hg hI ((hJn 0).mono (hJI 0)) hα x hx)
  have hDom(n:ℕ):∀ᵐ x ∂volume,‖B n x‖≤Vabs x+1:=by
    filter_upwards [hFinite] with x hx
    have H:=signedBand_abs_le_max hg (fun r hr=>hI r (hJI n hr)) (hJn n) hα x hx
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
      have hUx:0≤Vabs x:=ENNReal.toReal_nonneg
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



/-- Actual signed ball averages depend only on the Lebesgue equivalence
class of the datum for every positive radius, not just almost everywhere. -/
theorem signedBand_ae_congr {g h:X d→ℝ}(he:g=ᵐ[(volume:Measure (X d))]h)
    {I:Set ℝ}(hI:∀r∈I,0<r)(α:ℝ):signedBand I α g=signedBand I α h:=by
  funext x
  unfold signedBand
  congr 1
  ext v
  constructor <;> rintro ⟨z,hz,rfl⟩ <;> refine ⟨z,hz,?_⟩
  all_goals
    unfold bandValue
    rw [unitAvg_eq_ballAvg _ _ (hI z.1 hz.1),unitAvg_eq_ballAvg _ _ (hI z.1 hz.1)]
    unfold R136.ballAvg
    first | rw [integral_congr_ae (ae_restrict_of_ae he)] | rw [integral_congr_ae (ae_restrict_of_ae he.symm)]

theorem actual_signed_interval_from_smooth (hd:2≤d) {α C:ℝ}(hα:0≤α)(hC:0<C)
    {I:Set ℝ}(hI:∀r∈I,0<r)(J:ℕ→Set ℝ)(hJc:∀n,IsCompact (J n))
    (hJn:∀n,(J n).Nonempty)(hJm:Monotone J)(hJI:∀n,J n⊆I)(hCover:I⊆⋃n,J n)
    (ρ:ℕ→ℝ)(hρ:∀n,0<ρ n)(hρJ:∀n r,r∈J n→ρ n≤r)
    (hSmooth:∀g:X d→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→∀N:ℕ,
      (∫x,‖gradient (signedBand (J N) α g) x‖ ∂volume)≤C*(∫x,‖gradient g x‖ ∂volume))
    {g:X d→ℝ}(hg:Integrable g volume)(G:R136.PolarGradient univ g):
    LocallyIntegrable (signedBand I α g) volume ∧
    ∃ K:R136.PolarGradient univ (signedBand I α g),
      K.mass univ≤ENNReal.ofReal (3*(d:ℝ)*C)*G.mass univ:=by
  let g':=hg.1.mk g
  have hm:Measurable g':=hg.1.stronglyMeasurable_mk.measurable
  have he:g=ᵐ[(volume:Measure (X d))]g':=hg.1.ae_eq_mk
  have hi:Integrable g' volume:=hg.congr he
  rw [signedBand_ae_congr he hI α]
  exact actual_signed_interval_from_smooth_measurable hd hα hC hI J hJc hJn hJm hJI hCover ρ hρ hρJ hSmooth hm hi (R136.polarGradient_ae_congr G he)

end
end R17
