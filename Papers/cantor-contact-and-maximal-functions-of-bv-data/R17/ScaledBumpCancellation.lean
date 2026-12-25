import R17.DensityL1Receiver
import R17.CenterBumpLaw
import R17.PotentialRepresentation

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Literal physically dilated compact density, evaluated at the
difference of the actual source/target coordinates. -/
def dilatedKernel (ψ:X d→ℝ) (s:ℝ) (x y:X d):ℝ:=
  (s^d)⁻¹*ψ (s⁻¹ • (x-y))

lemma dilatedKernel_measurable {ψ:X d→ℝ} (hψ:Measurable ψ) (s:ℝ):
    Measurable (fun q:X d×X d=>dilatedKernel ψ s q.1 q.2):=by
  unfold dilatedKernel
  exact measurable_const.mul (hψ.comp (measurable_const.smul (measurable_fst.sub measurable_snd)))

lemma scaled_translate_integral (F:X d→ℝ) {s:ℝ} (hs:0<s) (y:X d):
    (∫x,(s^d)⁻¹*F (s⁻¹ • (x-y)) ∂volume)=∫x,F x ∂volume:=by
  rw [integral_const_mul]
  let J:=fun x:X d=>F (s⁻¹ • x)
  change (s^d)⁻¹*(∫x,J (x+ -y) ∂volume)=_
  rw [(measurePreserving_add_right (volume:Measure (X d)) (-y)).integral_comp
    (measurableEmbedding_addRight _) J]
  unfold J
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure (X d)) F s⁻¹ (hR:=inv_nonneg.mpr hs.le)
  simp only [finrank_euclideanSpace_fin,smul_eq_mul,inv_pow,inv_inv] at H
  rw [H,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hs.ne'),one_mul]

lemma scaled_translate_integrable (F:X d→ℝ) (hF:Integrable F volume) {s:ℝ} (hs:0<s) (y:X d):
    Integrable (fun x=>(s^d)⁻¹*F (s⁻¹ • (x-y))) volume:=by
  apply Integrable.const_mul _ _
  let J:=fun x:X d=>F (s⁻¹ • x)
  change Integrable (J ∘ fun x:X d=>x+ -y) volume
  apply (measurePreserving_add_right (volume:Measure (X d)) (-y)).integrable_comp_emb
    (measurableEmbedding_addRight _) |>.mpr
  unfold J
  exact (integrable_comp_smul_iff volume F (inv_ne_zero hs.ne')).mpr hF

lemma dilatedKernel_column_integrable {ψ:X d→ℝ} (hψ:Integrable ψ volume) {s:ℝ} (hs:0<s) (y:X d):
    Integrable (fun x=>dilatedKernel ψ s x y) volume:=scaled_translate_integrable ψ hψ hs y

lemma dilatedKernel_L1_mass {ψ:X d→ℝ} (hψ:Integrable ψ volume) {s:ℝ} (hs:0<s) (y:X d):
    (∫⁻x,ENNReal.ofReal |dilatedKernel ψ s x y| ∂volume)=ENNReal.ofReal (∫x,|ψ x| ∂volume):=by
  rw [←ofReal_integral_eq_lintegral_ofReal (dilatedKernel_column_integrable hψ hs y).abs
    (Eventually.of_forall (fun _=>abs_nonneg _))]
  congr 1
  simp only [dilatedKernel,abs_mul,abs_of_pos (inv_pos.mpr (pow_pos hs _))]
  exact scaled_translate_integral (fun x=>|ψ x|) hs y

/-- Actual scale-normalized L1 translation modulus. Scaling cancels
precisely the full volume Jacobian, so the constant depends only on
the unit bump, not on any physical scale or packet index. -/
theorem dilatedKernel_L1_difference {ψ:X d→ℝ} {K:ℝ≥0}
    (hψ:LipschitzWith K ψ) (hS:HasCompactSupport ψ) (R:ℝ) (hR:tsupport ψ⊆closedBall 0 R)
    {s:ℝ} (hs:0<s) (y z:X d):
    (∫⁻x,ENNReal.ofReal |dilatedKernel ψ s x y-dilatedKernel ψ s x z| ∂volume)≤
      ENNReal.ofReal (translationConstant ψ K R*min 1 (‖y-z‖/s)):=by
  have hI:Integrable ψ volume:=hψ.continuous.integrable_of_hasCompactSupport hS
  have hDiff : Integrable (fun x=>|dilatedKernel ψ s x y-dilatedKernel ψ s x z|) volume:=
    ((dilatedKernel_column_integrable hI hs y).sub (dilatedKernel_column_integrable hI hs z)).abs
  rw [←ofReal_integral_eq_lintegral_ofReal hDiff (Eventually.of_forall (fun _=>abs_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  let u:=s⁻¹ • (z-y)
  have he:∀x:X d,|dilatedKernel ψ s x y-dilatedKernel ψ s x z|=
      (s^d)⁻¹*|ψ (s⁻¹ • (x-z)+u)-ψ (s⁻¹ • (x-z))|:=by
    intro x
    unfold dilatedKernel
    rw [←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (pow_pos hs _))]
    have H:s⁻¹ • (x-y)=s⁻¹ • (x-z)+u:=by
      unfold u
      rw [←smul_add]
      congr 1
      abel
    rw [H]
  simp_rw [he]
  rw [scaled_translate_integral (fun x=>|ψ (x+u)-ψ x|) hs z]
  have H:=compact_lip_L1_translation_explicit hψ hS R hR u
  have hu:‖u‖=‖y-z‖/s:=by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),norm_sub_rev,div_eq_inv_mul]
  rwa [hu] at H

lemma dilatedKernel_row_density_integrable {ψ β:X d→ℝ} (hψ:Continuous ψ)
    (hS:HasCompactSupport ψ) (hm:Measurable β) (hβ:Integrable β volume) (s:ℝ) (x:X d):
    Integrable (fun y=>dilatedKernel ψ s x y*β y) volume:=by
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hψ
  apply (hβ.norm.const_mul (|(s^d)⁻¹| *max B 0)).mono'
  · exact (show Measurable (fun y=>dilatedKernel ψ s x y*β y) from
      ((dilatedKernel_measurable hψ.measurable s).comp (measurable_const.prod_mk measurable_id)).mul hm).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    simp only [dilatedKernel,norm_mul,Real.norm_eq_abs,abs_mul]
    calc
      _≤(|(s^d)⁻¹| *max B 0)*|β y|:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hB _).trans (le_max_left _ _)) (abs_nonneg _)) (abs_nonneg _)
      _=_:=by simp [mul_comm]

/-- Genuine H_k cancellation for one actual zero-mass packet β.
The L1 gain is r/s, capped by one; the density, ambient integral
and physical support are all literal. -/
theorem dilatedKernel_cancelled_density_L1 {ψ β:X d→ℝ} {K:ℝ≥0}
    (hψ:LipschitzWith K ψ) (hS:HasCompactSupport ψ) (R:ℝ) (hR:tsupport ψ⊆closedBall 0 R)
    (hm:Measurable β) (hβ:Integrable β volume) (h0:∫y,β y ∂volume=0)
    {s:ℝ} (hs:0<s) (z:X d) {r:ℝ} (hr:0≤r)
    (hβS:Function.support β⊆closedBall z r):
    (∫⁻x,ENNReal.ofReal |∫y,dilatedKernel ψ s x y*β y ∂volume| ∂volume)≤
      ENNReal.ofReal (translationConstant ψ K R*min 1 (r/s))*ENNReal.ofReal (∫y,|β y| ∂volume):=by
  refine signed_density_L1_cancel volume volume (dilatedKernel_measurable hψ.continuous.measurable s)
    hm hβ h0 measurableSet_closedBall hβS z
    (Eventually.of_forall (dilatedKernel_row_density_integrable hψ.continuous hS hm hβ s)) ?_
  intro y hy
  refine (dilatedKernel_L1_difference hψ hS R hR hs y z).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hC:0≤translationConstant ψ K R:=
    (mul_nonneg ENNReal.toReal_nonneg K.coe_nonneg).trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left (min_le_min_left _ (div_le_div_of_nonneg_right (show ‖y-z‖≤r by simpa [mem_closedBall,dist_eq_norm] using hy) hs.le)) hC

end
end R17
