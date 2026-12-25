import R17.OscillationSamples
import R17.ActualBumpGradient
import R17.AffineNormalize

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000
variable {d:ℕ} [Nonempty (Fin d)]

lemma unitAvg_shiftedInput (c y:X d) (g:X d→ℝ) (r:ℝ) :
    unitAvg (shiftedInput c g) y r=unitAvg g (c+y) r:=by
  unfold unitAvg R136.ballAvg shiftedInput
  simp only [add_assoc]

lemma signedBand_shiftedInput (c x:X d) (g:X d→ℝ) (J:Set ℝ) (α:ℝ):
    signedBand J α (shiftedInput c g) x=signedBand J α g (c+x):=by
  unfold signedBand
  congr 1
  ext a
  have H:∀p:ℝ×X d,bandValue (shiftedInput c g) x p=bandValue g (c+x) p:=by
    intro p
    unfold bandValue
    rw [unitAvg_shiftedInput]
    congr 1
    abel
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,(H p).symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,H p⟩

lemma signedBand_normalizedInput (c x:X d) (g:X d→ℝ) (J:Set ℝ) (α:ℝ) {s:ℝ} (hs:0<s):
    signedBand ((fun r:ℝ=>s⁻¹*r) '' J) α (normalizedInput c s g) x=
      signedBand J α g (c+s • x):=by
  unfold normalizedInput
  rw [signedBand_dilate,signedBand_shiftedInput]
  have H:((fun r:ℝ=>s*r) '' ((fun r:ℝ=>s⁻¹*r) '' J))=J:=by
    rw [image_image]
    have he:(fun r:ℝ=>s*(s⁻¹*r))=id:=by funext r;simp [←mul_assoc,hs.ne']
    rw [he,image_id]
  rw [H]

lemma bumpAverage_normalizedInput (c x:X d) (g:X d→ℝ) (r:ℝ) {s:ℝ} (hs:0<s):
    bumpAverage (s⁻¹*r) (normalizedInput c s g) x=bumpAverage r g (c+s • x):=by
  unfold bumpAverage
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  change g (c+s • (x-(s⁻¹*r) • z))=g (c+s • x-r • z)
  rw [smul_sub,smul_smul,←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  congr 1
  abel

def bumpBallRatio (d:ℕ):ℝ:=bumpNormConstant d 1*(volume (ball (0:X d) 1)).toReal

lemma bumpBallRatio_nonneg (d:ℕ):0≤bumpBallRatio d:=mul_nonneg
  (inv_nonneg.mpr (rawBump_integral_pos (d:=d) (by norm_num:(0:ℝ)<1)).le) ENNReal.toReal_nonneg

/-- Each actual convolution sample is bounded by the same actual
localized aperture maximal function, with radius-independent constant.
This uses the literal normalized kernel and the actual ball Haar volume. -/
theorem bumpAverage_local_abs_le_max {g:X d→ℝ} (hg:Continuous g)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B:ℝ} (hB:0≤B) (hb:∀z∈U,|g z-c₀|≤B)
    {α r:ℝ} (hα:0≤α) {x:X d} (hr:0<r) (hball:ball x r⊆U):
    |bumpAverage r g x-c₀|≤bumpBallRatio d*maxReal α (U.indicator (fun z=>|g z-c₀|)) x:=by
  let ψ:=normalizedBump (d:=d) 1
  let q:=fun y:X d=>dilatedKernel ψ r x y
  have hp:=normalizedBump_properties (d:=d) (by norm_num:(0:ℝ)<1)
  have hψ:=normalizedBump_uniform_lipschitz (d:=d) (by norm_num:(0:ℝ)<1)
  have hq:Measurable q:=by
    unfold q dilatedKernel
    exact measurable_const.mul (hψ.continuous.measurable.comp (measurable_const.smul (measurable_const.sub measurable_id)))
  have hqi:Integrable q volume:=by
    let F:=fun z:X d=>ψ (-z)
    have H:=scaled_translate_integrable F (hp.2.1.comp_neg) hr x
    convert H using 1
    funext y
    unfold q dilatedKernel F
    rw [←smul_neg,neg_sub]
  have hqn:∀z,0≤q z:=fun z=>mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hp.1 _)
  have hqm:(∫z,q z ∂volume)=1:=by
    have H:=bumpAverage_density hr (fun _:X d=>(1:ℝ)) x
    letI:IsProbabilityMeasure (bumpLaw d 1):=bumpLaw_probability (by norm_num)
    simpa [bumpAverage,q,ψ] using H.symm
  have hqs:Function.support q⊆ball x r:=by
    intro y hy
    have hψnz:ψ (r⁻¹ • (x-y))≠0:=by intro H;exact hy (by simp [q,dilatedKernel,H])
    have hu:=hp.2.2.2.2.1 hψnz
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hu
    rw [mem_ball,dist_eq_norm,norm_sub_rev]
    rw [←div_eq_inv_mul,div_lt_iff₀ hr,one_mul] at hu
    exact hu
  have hv:0<(volume (ball (0:X d) 1)).toReal:=ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hqb:∀z,q z≤bumpBallRatio d/(volume (ball x r)).toReal:=by
    intro z
    have H:=Measure.addHaar_ball_of_pos (volume:Measure (X d)) x hr
    rw [finrank_euclideanSpace_fin] at H
    rw [H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    have he:bumpBallRatio d/(r^d*(volume (ball (0:X d) 1)).toReal)=(r^d)⁻¹*bumpNormConstant d 1:=by
      unfold bumpBallRatio
      field_simp [pow_ne_zero _ hr.ne',hv.ne'] <;> ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg hr.le _))
    have hh:=normalizedBump_uniform_bound (d:=d) (by norm_num:(0:ℝ)<1) (r⁻¹ • (x-z))
    simpa [ψ,Real.norm_of_nonneg (hp.1 _)] using hh
  rw [bumpAverage_density hr]
  exact weightedSample_local_abs_le_max hg hq hqi hqn hqm hUm c₀ hB hb
    (bumpBallRatio_nonneg d) hr (by rw [dist_self];positivity) hball hqs hqb

/-- Compact bounded-radius sample geometry inside the fixed receiver:
all balls with normalized radius r≤2/L and aperture at most A lie
inside B(0,3) for each receiver point in closed B(0,1). -/
theorem normalized_sample_ball {A α L r:ℝ} (hα:0≤α) (ha:α≤A) (hL:2*A+4≤L)
    (hLp:0<L) (hr:0<r) (hru:r≤2/L) {x y:X d}
    (hx:x∈closedBall 0 1) (hy:dist y x≤α*r):
    ball y r⊆closedBall (0:X d) 3:=by
  intro z hz
  have H1:=dist_triangle z y x
  have H2:=dist_triangle z x (0:X d)
  rw [mem_ball] at hz
  rw [mem_closedBall] at hx ⊢
  have hR:(α+1)*r≤1:=by
    calc
      (α+1)*r≤(A+1)*(2/L):=mul_le_mul (by linarith) hru hr.le (by linarith)
      _≤1:=by rw [←mul_div_assoc];apply (div_le_iff₀ hLp).mpr;linarith
  linarith only [H1,H2,hz,hx,hy,hR]

lemma normalized_bump_ball {r:ℝ} (hr:r≤1) {x:X d} (hx:x∈closedBall 0 1):
    ball x r⊆closedBall (0:X d) 3:=by
  intro z hz
  have H:=dist_triangle z x (0:X d)
  rw [mem_ball] at hz
  rw [mem_closedBall] at hx ⊢
  linarith

end
end R17
