import R248.ActualBoundedExtension

/-! The centered local extension is the strong local L² limit of the
physical compactly supported truncations modulo constants. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def tailMass (d:ℕ) (R:ℝ):ℝ:=∫ y : Space d in outerRegion R,radialTail d ‖y‖

theorem tailMass_nonneg (d:ℕ) (R:ℝ):0≤tailMass d R:=by
  unfold tailMass
  apply integral_nonneg
  intro y
  change 0≤radialTail d ‖y‖
  unfold radialTail
  by_cases hy:‖y‖∈Ioi (1:ℝ)
  · rw [indicator_of_mem hy]
    positivity
  · rw [indicator_of_notMem hy]

theorem tailMass_tendsto {d:ℕ} (hd:0<d) (R:ℝ):
    Tendsto (fun n:ℕ=>tailMass d (R+n)) atTop (𝓝 0):=by
  unfold tailMass
  simp_rw [←integral_indicator (outerRegion_measurable (d:=d) _)]
  suffices H:Tendsto (fun (n:ℕ)=>∫ y:Space d,(outerRegion (R+n)).indicator (fun y=>radialTail d ‖y‖) y)
      atTop (𝓝 (∫ _ : Space d,(0:ℝ))) by simpa using H
  refine tendsto_integral_of_dominated_convergence (fun y=>‖radialTail d ‖y‖‖)
    (fun n=>(((radialTail_measurable d).comp continuous_norm.measurable).indicator (outerRegion_measurable (d:=d) _)).aestronglyMeasurable)
    (radialTail_integrable hd).norm ?_ ?_
  · intro n
    filter_upwards with y
    by_cases h:y∈outerRegion (R+n) <;> simp [h]
  · filter_upwards with y
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩:=exists_nat_gt (‖y‖-R)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnr:(N:ℝ)≤n:=by exact_mod_cast hn
    have h:y∉outerRegion (R+n):=by intro hy;change R+(n:ℝ)<‖y‖ at hy;linarith
    simp [h]

theorem kernelDecayConstant_nonneg (d:ℕ):0≤kernelDecayConstant d:=by unfold kernelDecayConstant;have :=rieszConstant_pos d;positivity

theorem localExtended_memLp {d:ℕ} (hd:0<d) (j:Fin d) {R:ℝ} (hR:1≤R)
    {S:Set (Space d)} (hS:MeasurableSet S) (hSf:volume S<∞) (hSR:∀ x∈S,2*‖x‖≤R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    MemLp (localExtended j R hf hbd) 2 (volume.restrict S):=by
  unfold localExtended
  apply ((Lp.memLp (riesz j (cutoffL2 R hf hbd))).restrict S).add
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hSf⟩
  apply (memLp_const (kernelDecayConstant d*(R/2)*tailMass d R)).mono'
    (tailCorrection_measurable j R hf).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS] with x hx
  have H:=tailCorrection_bound hd j hR hf hbd x (hSR x hx)
  change ‖tailCorrection j R f x‖≤kernelDecayConstant d*‖x‖*tailMass d R at H
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hSR x hx]) (kernelDecayConstant_nonneg d)) (tailMass_nonneg d R))

def extendedLocalLp {d:ℕ} (hd:0<d) (j:Fin d) {R:ℝ} (hR:1≤R)
    {S:Set (Space d)} (hS:MeasurableSet S) (hSf:volume S<∞) (hSR:∀ x∈S,2*‖x‖≤R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):Lp ℂ 2 (volume.restrict S):=
  (localExtended_memLp hd j hR hS hSf hSR hf hbd).toLp _

def originRingConstant {d:ℕ} (j:Fin d) (R T:ℝ) (f:Space d→ℂ):ℂ:=
  ∫ y in ringRegion R T,classicalKernel j (-y)*f y

def correctedCutoff {d:ℕ} (j:Fin d) (R T:ℝ) {f:Space d→ℂ}
    (hf:Measurable f) (hbd:∀ y,‖f y‖≤1) (x:Space d):ℂ:=
  riesz j (cutoffL2 T hf hbd) x-originRingConstant j R T f

theorem correctedCutoff_memLp {d:ℕ} (j:Fin d) (R T:ℝ)
    {S:Set (Space d)} (hSf:volume S<∞)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    MemLp (correctedCutoff j R T hf hbd) 2 (volume.restrict S):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hSf⟩
  exact ((Lp.memLp _).restrict S).sub (memLp_const _)

def correctedLocalLp {d:ℕ} (j:Fin d) (R T:ℝ) {S:Set (Space d)} (hSf:volume S<∞)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):Lp ℂ 2 (volume.restrict S):=
  (correctedCutoff_memLp j R T hSf hf hbd).toLp _

theorem extended_minus_corrected_ae {d:ℕ} (hd:0<d) (j:Fin d) {R T:ℝ} (hR:1≤R) (hRT:R≤T)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    ∀ᵐ x ∂(volume:Measure (Space d)), 2*‖x‖≤R →
      localExtended j R hf hbd x-correctedCutoff j R T hf hbd x=tailCorrection j T f x:=by
  filter_upwards [localExtended_ae_overlap hd j hR hRT hf hbd] with x hx
  intro hx1
  have H:=hx hx1
  unfold correctedCutoff originRingConstant
  change riesz j (cutoffL2 T hf hbd) x+tailCorrection j T f x-localExtended j R hf hbd x=_ at H
  linear_combination -H

theorem extendedLocalLp_tendsto {d:ℕ} (hd:0<d) (j:Fin d) {R:ℝ} (hR:1≤R)
    {S:Set (Space d)} (hS:MeasurableSet S) (hSf:volume S<∞) (hSR:∀ x∈S,2*‖x‖≤R)
    {f:Space d→ℂ} (hf:Measurable f) (hbd:∀ y,‖f y‖≤1):
    Tendsto (fun n:ℕ=>correctedLocalLp j R (R+n) hSf hf hbd) atTop
      (𝓝 (extendedLocalLp hd j hR hS hSf hSR hf hbd)):=by
  let μ:Measure (Space d):=volume.restrict S
  letI:IsFiniteMeasure μ:=⟨by simpa [μ] using hSf⟩
  let G:=extendedLocalLp hd j hR hS hSf hSR hf hbd
  let F:ℕ→Lp ℂ 2 μ:=fun n=>correctedLocalLp j R (R+n) hSf hf hbd
  let u:Lp ℂ 2 μ:=(memLp_const (1:ℂ)).toLp _
  let B:ℕ→ℝ:=fun n=>kernelDecayConstant d*(R/2)*tailMass d (R+n)
  have hdiff:∀ n,‖F n-G‖≤B n*‖u‖:=by
    intro n
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hRT:R≤R+(n:ℝ):=le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hAE:=ae_restrict_of_ae (extended_minus_corrected_ae hd j hR hRT hf hbd) (s:=S)
    filter_upwards [hAE,ae_restrict_mem hS,Lp.coeFn_sub (F n) G,
      (localExtended_memLp hd j hR hS hSf hSR hf hbd).coeFn_toLp,
      (correctedCutoff_memLp j R (R+n) hSf hf hbd).coeFn_toLp,
      (memLp_const (1:ℂ) (μ:=μ) (p:=2)).coeFn_toLp] with x hE hx hs hG hF hu
    rw [hs,Pi.sub_apply,show G x=localExtended j R hf hbd x from hG,
      show F n x=correctedCutoff j R (R+n) hf hbd x from hF,show u x=1 from hu,norm_one,mul_one,norm_sub_rev,hE (hSR x hx)]
    have H:=tailCorrection_bound hd j (by linarith : 1≤R+(n:ℝ)) hf hbd x ((hSR x hx).trans hRT)
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hSR x hx]) (kernelDecayConstant_nonneg d)) (tailMass_nonneg d _))
  have hB:Tendsto (fun n=>B n*‖u‖) atTop (𝓝 0):=by
    unfold B
    simpa using ((tendsto_const_nhds (x:=kernelDecayConstant d*(R/2))).mul (tailMass_tendsto hd R)).mul
      (tendsto_const_nhds (x:=‖u‖))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _=>norm_nonneg _) hdiff hB

end
end R248.Actual
