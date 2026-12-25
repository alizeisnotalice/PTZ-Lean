import R17.BallBands
import R136.BVIndicatorApprox
import R17.ActualStrongMax
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

def actualExhaustBand (N:ℕ):Set ℝ:=Icc ((2:ℝ)^N)⁻¹ ((2:ℝ)^(N+1))
lemma actualExhaust_lo_pos (N:ℕ):0<((2:ℝ)^N)⁻¹:=by positivity
lemma actualExhaust_lo_le_hi(N:ℕ):((2:ℝ)^N)⁻¹≤(2:ℝ)^(N+1):=by
  have h:(1:ℝ)≤(2:ℝ)^N:=one_le_pow₀ (by norm_num : 1≤(2:ℝ))
  exact (inv_le_one_of_one_le₀ h).trans (one_le_pow₀ (by norm_num : 1≤(2:ℝ)))
lemma actualExhaust_nonempty(N:ℕ):(actualExhaustBand N).Nonempty:=
  ⟨_,le_rfl,actualExhaust_lo_le_hi N⟩
lemma actualExhaust_mono:Monotone actualExhaustBand:=by
  intro n m hnm
  intro r hr
  exact ⟨((inv_le_inv₀ (by positivity : 0<(2:ℝ)^m) (by positivity : 0<(2:ℝ)^n)).mpr (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hnm)).trans hr.1,
    hr.2.trans (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by omega))⟩
lemma actualExhaust_covers {r:ℝ}(hr:0<r):∃N:ℕ,r∈actualExhaustBand N:=by
  have H:Tendsto (fun n:ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ)))
  have H':Tendsto (fun n:ℕ=>(2:ℝ)^(n+1)) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n,hn,hn'⟩:=((H.eventually (Iio_mem_nhds hr)).and (H'.eventually_ge_atTop r)).exists
  exact ⟨n,hn.le,hn'⟩

def exhaustBallVol (d N:ℕ):ℝ:=(volume (ball (0:X d) (((2:ℝ)^N)⁻¹))).toReal
lemma exhaustBallVol_pos (d N:ℕ):0<exhaustBallVol d N:=
  ENNReal.toReal_pos (measure_ball_pos volume _ (actualExhaust_lo_pos N)).ne' measure_ball_lt_top.ne

/-- Uniform true fixed-positive-radius L¹ receiver, with no continuity
assumption on either input. -/
theorem actual_bandValue_L1_bound {f g:X d→ℝ} (hf:Integrable f volume)(hg:Integrable g volume)
    {r₀:ℝ}(hr₀:0<r₀) {J:Set ℝ}(hJ:∀r∈J,r₀≤r) (α:ℝ)(x:X d)
    {z:ℝ×X d}(hz:z∈bandParam J α):
    |bandValue f x z-bandValue g x z|≤
      (∫y,|f y-g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal:=by
  have hr:=hr₀.trans_le (hJ z.1 hz.1)
  unfold bandValue
  rw [unitAvg_eq_ballAvg _ _ hr,unitAvg_eq_ballAvg _ _ hr]
  let c:=x-z.1 • z.2
  have H:=R136.ballAvg_sub_abs_le (z:=c) (s:=z.1) hf.integrableOn hg.integrableOn
  refine H.trans ?_
  have hI: (∫ y in ball c z.1,|f y-g y| ∂volume)≤∫ y,|f y-g y| ∂volume:=
    setIntegral_le_integral ((hf.sub hg).abs) (Eventually.of_forall fun _=>abs_nonneg _)
  have hV:(volume (ball (0:X d) r₀)).toReal≤(volume (ball c z.1)).toReal:=by
    have he:volume (ball c z.1)=volume (ball (0:X d) z.1):=by
      rw [R136.volume_ball_scale c hr,R136.volume_ball_scale (0:X d) hr]
    rw [he]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball (hJ z.1 hz.1)))
  have hV0:0<(volume (ball (0:X d) r₀)).toReal:=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr₀).ne' measure_ball_lt_top.ne
  exact (div_le_div_of_nonneg_right hI ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>abs_nonneg _) hV0 hV)

lemma actual_band_bddAbove {g:X d→ℝ}(hg:Integrable g volume) {r₀:ℝ}(hr₀:0<r₀)
    {J:Set ℝ}(hJ:∀r∈J,r₀≤r)(α:ℝ)(x:X d):
    BddAbove (bandValue g x '' bandParam J α):=by
  refine ⟨(∫y,|g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have H:=actual_bandValue_L1_bound hg (integrable_zero (X d) ℝ volume : Integrable (fun _:X d=>(0:ℝ)) volume) hr₀ hJ α x hz
  have h0:bandValue (fun _=>0) x z=0:=by
    unfold bandValue
    rw [unitAvg_eq_ballAvg _ _ (hr₀.trans_le (hJ z.1 hz.1))]
    simp [R136.ballAvg]
  rw [h0] at H
  exact (le_abs_self _).trans (by simpa using H)

/-- Every actual restricted band is uniformly stable under L¹
approximation, with the exact reciprocal smallest ball volume. -/
theorem actual_signedBand_L1_bound {f g:X d→ℝ} (hf:Integrable f volume)(hg:Integrable g volume)
    {r₀:ℝ}(hr₀:0<r₀) {J:Set ℝ}(hJ:∀r∈J,r₀≤r)(hJn:J.Nonempty)
    {α:ℝ}(hα:0≤α)(x:X d):
    |signedBand J α f x-signedBand J α g x|≤
      (∫y,|f y-g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal:=by
  let C:ℝ:=(∫y,|f y-g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal
  have hb:=bandParam_nonempty (d:=d) hJn hα
  have hfB:=actual_band_bddAbove hf hr₀ hJ α x
  have hgB:=actual_band_bddAbove hg hr₀ hJ α x
  have hLeft:signedBand J α f x≤signedBand J α g x+C:=by
    unfold signedBand
    apply csSup_le (hb.image _)
    rintro _ ⟨z,hz,rfl⟩
    have H:=actual_bandValue_L1_bound hf hg hr₀ hJ α x hz
    have h:=le_csSup hgB ⟨z,hz,rfl⟩
    linarith [le_abs_self (bandValue f x z-bandValue g x z)]
  have hRight:signedBand J α g x≤signedBand J α f x+C:=by
    unfold signedBand
    apply csSup_le (hb.image _)
    rintro _ ⟨z,hz,rfl⟩
    have H:=actual_bandValue_L1_bound hf hg hr₀ hJ α x hz
    have h:=le_csSup hfB ⟨z,hz,rfl⟩
    linarith [neg_abs_le (bandValue f x z-bandValue g x z)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma actual_bandValue_nonneg {g:X d→ℝ} (hN:∀y,0≤g y)(x:X d)(z:ℝ×X d)(hr:0<z.1):
    0≤bandValue g x z:=by
  unfold bandValue
  rw [unitAvg_eq_ballAvg _ _ hr]
  exact div_nonneg (integral_nonneg hN) ENNReal.toReal_nonneg

lemma actual_exhaustBand_nonneg {g:X d→ℝ} (hg:Integrable g volume)(hN:∀y,0≤g y)
    {α:ℝ}(hα:0≤α)(N:ℕ)(x:X d):0≤signedBand (actualExhaustBand N) α g x:=by
  obtain ⟨z,hz⟩:=bandParam_nonempty (d:=d) (actualExhaust_nonempty N) hα
  exact (actual_bandValue_nonneg hN x z ((actualExhaust_lo_pos N).trans_le hz.1.1)).trans
    (le_csSup (actual_band_bddAbove hg (actualExhaust_lo_pos N) (fun _ h=>h.1) α x) ⟨z,hz,rfl⟩)

lemma actual_exhaustBand_mono {g:X d→ℝ} (hg:Integrable g volume)
    {α:ℝ}(hα:0≤α)(x:X d):Monotone (fun N=>signedBand (actualExhaustBand N) α g x):=by
  intro n m hnm
  unfold signedBand
  apply csSup_le ((bandParam_nonempty (d:=d) (actualExhaust_nonempty n) hα).image _)
  rintro _ ⟨z,hz,rfl⟩
  exact le_csSup (actual_band_bddAbove hg (actualExhaust_lo_pos m) (fun _ h=>h.1) α x)
    ⟨z,⟨actualExhaust_mono hnm hz.1,hz.2⟩,rfl⟩

lemma actual_ballAvg_ofReal {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤g y)(y:X d)
    {r:ℝ}(hr:0<r):ENNReal.ofReal (R136.ballAvg g y r)=R136.posBallAvg (fun x=>ENNReal.ofReal (g x)) y r:=by
  rw [R136.posBallAvg_real_local hg.locallyIntegrable hN y hr]
  unfold R136.ballAvg R136.realBallMean
  rw [div_eq_mul_inv,mul_comm]

/-- True all-radii maximal supremum is exactly the monotone supremum
of the actual symmetric compact dyadic radius bands, including infinite
values; no continuity or selection assumption on the input. -/
theorem actual_exhaustBand_sup {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤g y)
    {α:ℝ}(hα:0≤α)(x:X d):
    (⨆N:ℕ,ENNReal.ofReal (signedBand (actualExhaustBand N) α g x))=
      R136.posMax α (fun y=>ENNReal.ofReal (g y)) x:=by
  let M:=R136.posMax α (fun y=>ENNReal.ofReal (g y)) x
  apply le_antisymm
  · apply iSup_le
    intro N
    by_cases hMt:M=⊤
    · exact le_top.trans_eq hMt.symm
    · have H:signedBand (actualExhaustBand N) α g x≤M.toReal:=by
        unfold signedBand
        apply csSup_le ((bandParam_nonempty (d:=d) (actualExhaust_nonempty N) hα).image _)
        rintro _ ⟨z,hz,rfl⟩
        have hr:0<z.1:=(actualExhaust_lo_pos N).trans_le hz.1.1
        have hn:‖z.2‖≤α:=by simpa [mem_closedBall,dist_zero_right] using hz.2
        have hxy:dist (x-z.1 • z.2) x≤α*z.1:=by
          rw [dist_eq_norm,show x-z.1 • z.2-x=-(z.1 • z.2) by abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
          exact mul_le_mul_of_nonneg_right hn hr.le
        have H:=R136.posAvg_le_max (g:=fun y=>ENNReal.ofReal (g y)) hr hxy
        unfold bandValue
        rw [unitAvg_eq_ballAvg _ _ hr]
        have H':ENNReal.ofReal (R136.ballAvg g (x-z.1 • z.2) z.1)≤ENNReal.ofReal M.toReal:=by
          rw [actual_ballAvg_ofReal hg hN _ hr,ENNReal.ofReal_toReal hMt]
          exact H
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp H'
      exact (ENNReal.ofReal_le_ofReal H).trans_eq (ENNReal.ofReal_toReal hMt)
  · apply le_of_not_gt
    intro hbad
    obtain ⟨r,hr,y,hxy,havg⟩:=R136.posMax_witness hbad
    obtain ⟨N,hN'⟩:=actualExhaust_covers hr
    let z:ℝ×X d:=(r,r⁻¹ • (x-y))
    have hNorm:‖z.2‖≤α:=by
      change ‖r⁻¹ • (x-y)‖≤α
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      have H:‖x-y‖≤α*r:=by simpa [dist_eq_norm,norm_sub_rev] using hxy
      rw [mul_comm,←div_eq_mul_inv]
      exact (div_le_iff₀ hr).mpr H
    have hz:z∈bandParam (actualExhaustBand N) α:=⟨hN',by simpa using hNorm⟩
    have he:x-z.1 • z.2=y:=by
      change x-r • (r⁻¹ • (x-y))=y
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,sub_sub_cancel]
    have H:=le_csSup (actual_band_bddAbove hg (actualExhaust_lo_pos N) (fun _ h=>h.1) α x) ⟨z,hz,rfl⟩
    unfold bandValue at H
    rw [he,unitAvg_eq_ballAvg _ _ hr] at H
    have HH: R136.posBallAvg (fun y=>ENNReal.ofReal (g y)) y r≤ENNReal.ofReal (signedBand (actualExhaustBand N) α g x):=by
      rw [←actual_ballAvg_ofReal hg hN _ hr]
      exact ENNReal.ofReal_le_ofReal H
    exact (not_lt_of_ge (HH.trans (le_iSup (fun N:ℕ=>ENNReal.ofReal (signedBand (actualExhaustBand N) α g x)) N))) havg

/-- At each point of finite actual maximal value the real compact-band
values converge to the actual real maximal value monotonically. -/
theorem actual_exhaustBand_tendsto {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤g y)
    {α:ℝ}(hα:0≤α)(x:X d)(hM:R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤):
    Tendsto (fun N=>signedBand (actualExhaustBand N) α g x) atTop (𝓝 (maxReal α g x)):=by
  have H:=tendsto_atTop_iSup (f:=fun N:ℕ=>ENNReal.ofReal (signedBand (actualExhaustBand N) α g x))
    (fun n m h=>ENNReal.ofReal_le_ofReal (actual_exhaustBand_mono hg hα x h))
  rw [actual_exhaustBand_sup hg hN hα x] at H
  have H':= (ENNReal.continuousAt_toReal hM).tendsto.comp H
  exact H'.congr (fun n=>ENNReal.toReal_ofReal (actual_exhaustBand_nonneg hg hN hα n x))

lemma actual_exhaustBand_le_max {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤g y)
    {α:ℝ}(hα:0≤α)(x:X d)(hM:R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤)(N:ℕ):
    signedBand (actualExhaustBand N) α g x ≤ maxReal α g x:=by
  have H:=le_iSup (fun N:ℕ=>ENNReal.ofReal (signedBand (actualExhaustBand N) α g x)) N
  rw [actual_exhaustBand_sup hg hN hα x] at H
  have HH:=ENNReal.toReal_mono hM H
  rw [ENNReal.toReal_ofReal (actual_exhaustBand_nonneg hg hN hα N x)] at HH
  exact HH

end
end R17
