import R17.WeightedPotential
import R17.PotentialSupport

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialCoord (ψ:X d→ℝ) (i:Fin d) (x y:X d):ℝ :=
    (potentialKernel ψ x y) i

lemma potentialCoord_measurable {ψ:X d→ℝ} (hψ:Measurable ψ) (i:Fin d):
    Measurable (fun q:X d×X d=>potentialCoord ψ i q.1 q.2) :=
  (EuclideanSpace.proj i).continuous.measurable.comp (potentialKernel_measurable hψ)

lemma potentialCoord_abs_le (ψ:X d→ℝ) (i:Fin d) (x y:X d):
    |potentialCoord ψ i x y|≤‖potentialKernel ψ x y‖ :=
  by simpa [potentialCoord,Real.norm_eq_abs] using (PiLp.norm_apply_le (potentialKernel ψ x y) i)

lemma potentialCoord_sub_abs_le (ψ:X d→ℝ) (i:Fin d) (x y y':X d):
    |potentialCoord ψ i x y-potentialCoord ψ i x y'|≤‖potentialKernel ψ x y-potentialKernel ψ x y'‖ :=
  by simpa [potentialCoord,Real.norm_eq_abs] using (PiLp.norm_apply_le (potentialKernel ψ x y-potentialKernel ψ x y') i)

def potentialSizeMomentConstant (d:ℕ) (B R:ℝ):ℝ≥0∞ :=
  let p:=potentialExponent d
  ENNReal.ofReal ((potentialSizeConstant d B R)^p)*
    ((d:ℝ≥0∞)*volume (ball (0:X d) 1)*ENNReal.ofReal ((3*R)^(p/2)/(p/2)))

theorem potentialCoord_pair_size {ψ β:X d→ℝ} (hψ:Measurable ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) {B R:ℝ}
    (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤B) (hβS:Function.support β⊆closedBall 0 R)
    (hd:1≤d) (i:Fin d):
    let p:=potentialExponent d
    (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤
      potentialSizeMomentConstant d B R*(ENNReal.ofReal (∫ y,|β y| ∂volume))^p := by
  let p:=potentialExponent d
  change (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤_
  have hp:=potentialExponent_gt_one hd
  refine signed_density_moment volume (volume.restrict (closedBall (0:X d) R)) (potentialCoord_measurable hψ i)
    hβm hβ measurableSet_closedBall hβS hp ?_
  intro y hy
  refine (lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (abs_nonneg _) (potentialCoord_abs_le ψ i x y) (by linarith:0≤p)))).trans ?_
  exact potentialKernel_size_moment hψ hB hR hS hbound hd (by simpa using hy)

lemma potentialCoord_pair_integrable {ψ β:X d→ℝ} (hψ:Measurable ψ) (hβm:Measurable β)
    {B R T:ℝ} (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤B) (hβS:Function.support β⊆closedBall 0 R)
    (hT:0≤T) (hβb:∀y,|β y|≤T) {x:X d} (hx:‖x‖≤R) (i:Fin d):
    Integrable (fun y=>potentialCoord ψ i x y*β y) volume := by
  have hI:IntegrableOn (fun y=>potentialKernel ψ x y) (closedBall 0 R) volume:=
    potentialKernel_integrable_source hψ hB hR hS hb hx
  have H:IntegrableOn (fun y=>potentialCoord ψ i x y*β y) (closedBall 0 R) volume:=by
    apply (hI.norm.const_mul T).mono' (((potentialCoord_measurable hψ i).comp
      (measurable_const.prod_mk measurable_id)).mul hβm).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (potentialCoord_abs_le ψ i x y) (hβb y) (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have he:(fun y=>potentialCoord ψ i x y*β y)=(closedBall (0:X d) R).indicator (fun y=>potentialCoord ψ i x y*β y):=by
    funext y
    by_cases hy:y∈closedBall (0:X d) R
    · rw [indicator_of_mem hy]
    · have hzero:β y=0:=by by_contra hne;exact hy (hβS hne)
      rw [indicator_of_notMem hy,hzero,mul_zero]
  rw [he,integrable_indicator_iff measurableSet_closedBall]
  exact H

/-- Actual p*-moment of one localized zero-mass derivative component;
the exact sqrt diameter improvement is inherited from source K,
and the integrability needed for subtracting K(x,z₀) is proved
from the genuine radial singularity and bounded input density. -/
theorem potentialCoord_pair_cancel {ψ β:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) (h0:∫ y,β y ∂volume=0)
    {B R T D:ℝ} (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤B) {S:Set (X d)} (hSm:MeasurableSet S)
    (hβS:Function.support β⊆S) (hSb:S⊆closedBall 0 R)
    (hT:0≤T) (hβb:∀y,|β y|≤T) (hD:0≤D) (z₀:X d) (hdiam:∀y∈S,‖y-z₀‖≤D)
    (hd:1≤d) (i:Fin d) :
    let p:=potentialExponent d
    (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤
      potentialMomentConstant d B (L:ℝ) R*ENNReal.ofReal (D^(p/2))*
        (ENNReal.ofReal (∫ y,|β y| ∂volume))^p := by
  let p:=potentialExponent d
  change (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤_
  have hp:=potentialExponent_gt_one hd
  have hi:∀ᵐ x∂(volume:Measure (X d)).restrict (closedBall 0 R),
      Integrable (fun y=>potentialCoord ψ i x y*β y) volume := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact potentialCoord_pair_integrable hψ.continuous.measurable hβm hB hR hS hb
      (hβS.trans hSb) hT hβb (by simpa using hx) i
  refine signed_density_moment_cancel volume (volume.restrict (closedBall (0:X d) R))
    (potentialCoord_measurable hψ.continuous.measurable i) hβm hβ h0 hSm hβS hp z₀ hi ?_
  intro y hy
  have H := potentialKernel_difference_moment hψ hB hR hS hb hd y z₀
  refine ((lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (abs_nonneg _) (potentialCoord_sub_abs_le ψ i x y z₀) (by linarith:0≤p)))).trans H).trans ?_
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (norm_nonneg _) (hdiam y hy) (by linarith:0≤p/2))) _

end
end R17
