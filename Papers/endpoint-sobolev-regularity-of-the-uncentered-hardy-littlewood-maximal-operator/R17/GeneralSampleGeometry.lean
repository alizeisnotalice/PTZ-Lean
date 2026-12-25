import R17.GeneralBandScaling
import R17.GeneralAverageDerivative
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]

lemma generalFiniteBand_mono_radius (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J J':Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hJ':IsCompact J') (hsub:J⊆J') (x:X d):
    generalFiniteBand F g J x≤generalFiniteBand F g J' x:=by
  obtain ⟨i,p,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
  rw [he]
  exact generalFiniteBand_ge_value F hg hJ' i x ⟨hsub hp.1,hp.2⟩

lemma generalFiniteBand_shiftedInput (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (c x:X d):
    generalFiniteBand F (shiftedInput c g) J x=generalFiniteBand F g J (c+x):=by
  have heq (i:I) (p:ℝ×X d):
      pairValue (F i) (shiftedInput c g) x p=pairValue (F i) g (c+x) p:=by
    unfold pairValue kernelAvg shiftedInput
    simp only [add_assoc,add_sub_assoc]
  have hgc:Continuous (shiftedInput c g):=hg.comp (continuous_const.add continuous_id)
  apply le_antisymm
  · obtain ⟨i,p,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hgc hJ hJn x
    rw [he,heq]
    exact generalFiniteBand_ge_value F hg hJ i _ hp
  · obtain ⟨i,p,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn (c+x)
    rw [he,←heq]
    exact generalFiniteBand_ge_value F hgc hJ i _ hp

lemma generalFiniteBand_normalizedInput (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    {s:ℝ} (hs:0<s) (c x:X d):
    generalFiniteBand F (normalizedInput c s g) ((fun r:ℝ=>s⁻¹*r) '' J) x=
      generalFiniteBand F g J (c+s • x):=by
  unfold normalizedInput
  have he:(fun r:ℝ=>s⁻¹*r)=(fun r:ℝ=>r/s):=by funext r;rw [div_eq_inv_mul]
  have hgc:Continuous (shiftedInput c g):=hg.comp (continuous_const.add continuous_id)
  rw [he,generalFiniteBand_dilate F hρ hgc hs hJ hJn,
    generalFiniteBand_shiftedInput F hρ hg hJ hJn]

def generalKernelBallRatio (d:ℕ) (B:ℝ):ℝ:=B*2^d*(volume (ball (0:X d) 1)).toReal
lemma generalKernelBallRatio_nonneg {B:ℝ} (hB:0≤B):
    0≤generalKernelBallRatio d B:=by unfold generalKernelBallRatio;positivity

lemma scaledDensity_integrable (k:GeneralDensity d B) (c:X d) {r:ℝ} (hr:0<r):
    Integrable (fun z=>scaledDensity k r (z-c)) volume:=by
  exact scaled_translate_integrable k.density k.integrable_density hr c

lemma kernelAvg_local_abs_le_max (k:GeneralDensity d B) {g:X d→ℝ} (hg:Continuous g)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {T:ℝ} (hT:0≤T) (hb:∀z∈U,|g z-c₀|≤T)
    {r:ℝ} {x c:X d} (hr:0<r) (hxy:dist c x≤r)
    (hball:ball c (2*r)⊆U):
    |kernelAvg k g c r-c₀|≤generalKernelBallRatio d B*maxReal 1 (U.indicator (fun z=>|g z-c₀|)) x:=by
  let q:=fun z:X d=>scaledDensity k r (z-c)
  have hq:Measurable q:=(scaledDensity_measurable k r).comp (by fun_prop)
  have hqi:=scaledDensity_integrable k c hr
  have hqn:∀z,0≤q z:=fun z=>scaledDensity_nonneg k hr _
  have hqm:(∫z,q z ∂volume)=1:=by
    have H:=kernelAvg_density k (fun _:X d=>(1:ℝ)) c hr
    letI:IsProbabilityMeasure (densityLaw k):=densityLaw_probability k
    simpa [kernelAvg,q] using H.symm
  have hqs:Function.support q⊆ball c (2*r):=by
    intro z hz
    have H:=scaledDensity_support k hr (show scaledDensity k r (z-c)≠0 from hz)
    have hN:‖z-c‖≤r:=by simpa using H
    rw [mem_ball,dist_eq_norm]
    linarith
  have hv:0<(volume (ball (0:X d) 1)).toReal:=unitVolume_real_pos d
  have hqb:∀z,q z≤generalKernelBallRatio d B/(volume (ball c (2*r))).toReal:=by
    intro z
    have H:=Measure.addHaar_ball_of_pos (volume:Measure (X d)) c (by positivity:0<2*r)
    rw [finrank_euclideanSpace_fin] at H
    rw [H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity:0≤(2*r)^d)]
    have he:generalKernelBallRatio d B/((2*r)^d*(volume (ball (0:X d) 1)).toReal)=(r^d)⁻¹*B:=by
      unfold generalKernelBallRatio
      rw [mul_pow]
      field_simp [pow_ne_zero _ hr.ne',hv.ne'] <;> ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (k.bounded _) (inv_nonneg.mpr (pow_nonneg hr.le _))
  have hratio:0≤generalKernelBallRatio d B:=generalKernelBallRatio_nonneg ((k.nonnegative 0).trans (k.bounded 0))
  rw [kernelAvg_density k g c hr]
  have he:(∫z,g z*scaledDensity k r (z-c) ∂volume)=∫z,q z*g z ∂volume:=by simp [q,mul_comm]
  rw [he]
  exact weightedSample_local_abs_le_max hg hq hqi hqn hqm hUm c₀ hT hb hratio (by positivity)
    (by simpa using hxy.trans (by linarith: r≤2*r)) hball hqs hqb

/-- Uniform local oscillation sample domination with exact source densities. -/
theorem generalFiniteBand_local_abs_le_max (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ) {T:ℝ} (hT:0≤T)
    (hb:∀z∈U,|g z-c₀|≤T)
    {x:X d} (hr:∀r∈J,0<r)
    (hball:∀r∈J,∀c:X d,dist c x≤r→ball c (2*r)⊆U):
    |generalFiniteBand F g J x-c₀|≤generalKernelBallRatio d B*maxReal 1 (U.indicator (fun z=>|g z-c₀|)) x:=by
  obtain ⟨idx,⟨r,b⟩,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
  have hbr:‖b‖≤1:=by simpa using (F idx).L.bounded_body hp.2
  have hr':0<r:=hr r hp.1
  have hc:dist (x-r • b) x≤r:=by
    rw [dist_eq_norm,show x-r • b-x= -(r • b) by abel,norm_neg,norm_smul,Real.norm_of_nonneg hr'.le]
    exact (mul_le_mul_of_nonneg_left hbr hr'.le).trans_eq (mul_one _)
  rw [he,pairValue]
  exact kernelAvg_local_abs_le_max (F idx).κ hg hUm c₀ hT hb hr' hc (hball r hp.1 _ hc)

lemma normalized_general_sample_ball {L r:ℝ} (hL:6≤L)
    (hr:0<r) (hru:r≤2/L) {x c:X d} (hx:x∈closedBall 0 1) (hc:dist c x≤r):
    ball c (2*r)⊆closedBall (0:X d) 3:=by
  intro y hy
  have hr':3*r≤1:=by
    refine (mul_le_mul_of_nonneg_left hru (by norm_num)).trans ?_
    rw [←mul_div_assoc]
    exact (div_le_iff₀ (by linarith : 0<L)).mpr (by linarith)
  have hx':dist x 0≤1:=hx
  have hy':dist y c<2*r:=hy
  change dist y 0≤3
  linarith [dist_triangle y c x,dist_triangle y x (0:X d)]
end
end R17
