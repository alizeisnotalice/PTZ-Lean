import R17.ActualSampleErrors
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}[Nonempty (Fin d)]

lemma vector_sample_L1_self {F:X d→X d}(hF:Integrable F volume)(c:X d){r:ℝ}(hr:0<r):
    ‖vectorBallAvg F c r‖≤(∫y,‖F y‖)/((volume (ball (0:X d) 1)).toReal*r^d):=by
  rw [vectorBallAvg_eq _ _ hr,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hF.norm (Eventually.of_forall fun _=>norm_nonneg _))) (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq ?_
  rw [volume_ball_scale c hr,unitVolume,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _),mul_comm]
  ring

lemma sample_radius_volume_lower {r:ℝ}(hr:1≤r):
    r≤r^d:=by
  have hd:0<d:=by simpa using Fintype.card_pos (α:=Fin d)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ']
  exact le_mul_of_one_le_right (zero_le_one.trans hr) (one_le_pow₀ hr)

lemma uniform_integral_norm_budget {E:Type*}[NormedAddCommGroup E]
    {F:X d→E}(hF:Integrable F volume)(Fs:ℕ→X d→E)(hFs:∀n,Integrable (Fs n) volume)
    (hT:Tendsto (fun n=>∫x,‖Fs n x-F x‖ ∂volume) atTop (𝓝 0)):
    ∀ᶠ n in atTop,(∫x,‖Fs n x‖ ∂volume)≤(∫x,‖F x‖ ∂volume)+1:=by
  filter_upwards [hT.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
  have hi:Integrable (fun x=>‖Fs n x-F x‖+‖F x‖) volume:=((hFs n).sub hF).norm.add hF.norm
  have hB:(∫x,‖Fs n x‖ ∂volume)≤∫x,‖Fs n x-F x‖+‖F x‖ ∂volume:=
    integral_mono (hFs n).norm hi fun x=>by simpa using norm_sub_le (Fs n x-F x) (-F x)
  have hI:Integrable (fun x=>‖Fs n x-F x‖) volume:=((hFs n).sub hF).norm
  rw [integral_add hI hF.norm] at hB
  linarith

lemma large_scalar_samples_small {gs:ℕ→X d→ℝ}(hgs:∀n,Integrable (gs n) volume)
    (hN:∀n x,0≤gs n x){M:ℝ}(hM:0≤M)(hB:∀ᶠ n in atTop,∫y,gs n y≤M):
    ∀ε:ℝ,0<ε→∃R:ℝ,0<R∧∀ᶠ n in atTop,∀r:ℝ,R<r→∀c:X d,ballAvg (gs n) c r<ε:=by
  intro ε hε
  let ω:ℝ:=(volume (ball (0:X d) 1)).toReal
  have hω:0<ω:=unitVolume_real_pos d
  let R:=max (1:ℝ) (M/(ω*ε)+1)
  have hR:1≤R:=le_max_left _ _
  refine ⟨R,zero_lt_one.trans_le hR,?_⟩
  filter_upwards [hB] with n hn r hr c
  have hr':0<r:=zero_lt_one.trans (hR.trans_lt hr)
  have hpow:=sample_radius_volume_lower (d:=d) (hR.trans hr.le)
  have hThreshold:M/(ω*ε)<r:=(lt_of_lt_of_le (by linarith) (le_max_right 1 (M/(ω*ε)+1))).trans hr
  refine (actual_ballAvg_input_L1_bound (hgs n) (hN n) c hr').trans_lt ?_
  change (∫y,gs n y)/(ω*r^d)<ε
  apply (div_lt_iff₀ (mul_pos hω (pow_pos hr' _))).mpr
  exact hn.trans_lt (by
    have hh: M<r*(ω*ε):=(div_lt_iff₀ (mul_pos hω hε)).mp hThreshold
    nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hω.le hε.le)])

lemma large_vector_samples_small {Fs:ℕ→X d→X d}(hFs:∀n,Integrable (Fs n) volume)
    {M:ℝ}(hM:0≤M)(hB:∀ᶠ n in atTop,∫y,‖Fs n y‖≤M):
    ∀ε:ℝ,0<ε→∃R:ℝ,0<R∧∀ᶠ n in atTop,∀r:ℝ,R<r→∀c:X d,‖vectorBallAvg (Fs n) c r‖<ε:=by
  intro ε hε
  let ω:ℝ:=(volume (ball (0:X d) 1)).toReal
  have hω:0<ω:=unitVolume_real_pos d
  let R:=max (1:ℝ) (M/(ω*ε)+1)
  have hR:1≤R:=le_max_left _ _
  refine ⟨R,zero_lt_one.trans_le hR,?_⟩
  filter_upwards [hB] with n hn r hr c
  have hr':0<r:=zero_lt_one.trans (hR.trans_lt hr)
  have hpow:=sample_radius_volume_lower (d:=d) (hR.trans hr.le)
  have hThreshold:M/(ω*ε)<r:=(lt_of_lt_of_le (by linarith) (le_max_right 1 (M/(ω*ε)+1))).trans hr
  refine (vector_sample_L1_self (hFs n) c hr').trans_lt ?_
  change (∫y,‖Fs n y‖)/(ω*r^d)<ε
  apply (div_lt_iff₀ (mul_pos hω (pow_pos hr' _))).mpr
  exact hn.trans_lt (by
    have hh: M<r*(ω*ε):=(div_lt_iff₀ (mul_pos hω hε)).mp hThreshold
    nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hω.le hε.le)])

end
end R17
