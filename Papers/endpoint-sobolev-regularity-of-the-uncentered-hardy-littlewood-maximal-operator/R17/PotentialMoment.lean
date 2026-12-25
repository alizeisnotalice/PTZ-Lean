import R17.PotentialNorm
import R17.PotentialKernelBounds

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def nearRadial (y:X d) (R q:ℝ) : X d→ℝ≥0∞ :=
  ({x:X d|0<‖x-y‖∧‖x-y‖<R}:Set (X d)).indicator (fun x=>ENNReal.ofReal (‖x-y‖^q))

def farRadial (y:X d) (R q:ℝ) : X d→ℝ≥0∞ :=
  ({x:X d|R<‖x-y‖}:Set (X d)).indicator (fun x=>ENNReal.ofReal (‖x-y‖^q))

lemma nearRadial_measurable (y:X d) (R q:ℝ) : Measurable (nearRadial y R q) :=
  (((measurable_id.sub measurable_const).norm.pow_const q).ennreal_ofReal).indicator
    ((measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm).inter
      (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const))

lemma farRadial_measurable (y:X d) (R q:ℝ) : Measurable (farRadial y R q) :=
  (((measurable_id.sub measurable_const).norm.pow_const q).ennreal_ofReal).indicator
    (measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm)

lemma nearRadial_integral (y:X d) {R q:ℝ} (hR:0<R) (hq:0<q+(d:ℝ)) :
    (∫⁻ x,nearRadial y R q x ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*ENNReal.ofReal (R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  unfold nearRadial
  rw [lintegral_indicator (show MeasurableSet {x:X d|0<‖x-y‖∧‖x-y‖<R} from
    (measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm).inter
      (measurableSet_lt (measurable_id.sub measurable_const).norm measurable_const))]
  exact radial_power_inside_translate hR hq y

lemma farRadial_integral (y:X d) {R q:ℝ} (hR:0<R) (hq:q+(d:ℝ)<0) :
    (∫⁻ x,farRadial y R q x ∂volume)=
      (d:ℝ≥0∞)*volume (ball (0:X d) 1)*ENNReal.ofReal (-R^(q+(d:ℝ))/(q+(d:ℝ))) := by
  unfold farRadial
  rw [lintegral_indicator (show MeasurableSet {x:X d|R<‖x-y‖} from
    measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm)]
  exact radial_power_outside_translate hR hq y

lemma potentialKernel_self (ψ:X d→ℝ) (x:X d) : potentialKernel ψ x x=0 := by
  simp [potentialKernel]

lemma potential_size_nonneg (d:ℕ) {B R:ℝ} (hB:0≤B) (hR:0<R):
    0≤potentialSizeConstant d B R := by unfold potentialSizeConstant;positivity
lemma potential_diff_nonneg (d:ℕ) {B L R:ℝ} (hB:0≤B) (hL:0≤L) (hR:0<R):
    0≤potentialDiffConstant d B L R := by
  unfold potentialDiffConstant
  exact add_nonneg (potential_size_nonneg d hB hR) (by positivity)

lemma potentialKernel_size_moment_point {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R) (hbound:∀x,|ψ x|≤B)
    {p:ℝ} (hp:0<p) {x y:X d} (hx:‖x‖≤R) {T:ℝ} (hy:‖x-y‖<T) :
    ENNReal.ofReal (‖potentialKernel ψ x y‖^p)≤
      ENNReal.ofReal ((potentialSizeConstant d B R)^p)*
        nearRadial y T ((1-(d:ℝ))*p) x := by
  by_cases he:x=y
  · subst y
    simp [potentialKernel_self,Real.zero_rpow hp.ne']
  · have hr:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr he)
    unfold nearRadial
    rw [indicator_of_mem (show x∈{x:X d|0<‖x-y‖∧‖x-y‖<T} from ⟨hr,hy⟩)]
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (potential_size_nonneg d hB hR) _)]
    apply ENNReal.ofReal_le_ofReal
    have H:=Real.rpow_le_rpow (norm_nonneg _)
      (potentialKernel_size hψ hB hR hS hbound hx he) hp.le
    rwa [Real.mul_rpow (potential_size_nonneg d hB hR) (Real.rpow_nonneg (norm_nonneg _) _),
      ←Real.rpow_mul (norm_nonneg _)] at H

/-- Actual source kernel uniform p*-moment on the geometric receiver
closed ball of radius R; points y belong to that same ball. -/
theorem potentialKernel_size_moment {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R) (hbound:∀x,|ψ x|≤B)
    (hd:1≤d) {y:X d} (hy:‖y‖≤R) :
    let p:=potentialExponent d
    (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y‖^p) ∂volume)≤
      ENNReal.ofReal ((potentialSizeConstant d B R)^p)*
        ((d:ℝ≥0∞)*volume (ball (0:X d) 1)*ENNReal.ofReal ((3*R)^(p/2)/(p/2))) := by
  let p:=potentialExponent d
  change (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y‖^p) ∂volume)≤_
  have hp:0<p:=(by norm_num : (0:ℝ)<1).trans (potentialExponent_gt_one hd)
  have hq: (1-(d:ℝ))*p+(d:ℝ)=p/2:=(potentialExponent_identities hd).1
  have Hpoint:∀x∈closedBall (0:X d) R,ENNReal.ofReal (‖potentialKernel ψ x y‖^p)≤
      ENNReal.ofReal ((potentialSizeConstant d B R)^p)*nearRadial y (3*R) ((1-(d:ℝ))*p) x:=by
    intro x hx
    have hnorm:‖x‖≤R:=by simpa using hx
    exact potentialKernel_size_moment_point hψ hB hR hS hbound hp hnorm
      (by have H:=norm_sub_le x y; linarith)
  have H1:=lintegral_mono_ae (((ae_restrict_iff' measurableSet_closedBall).mpr
    (Eventually.of_forall Hpoint)):∀ᵐ x ∂(volume:Measure (X d)).restrict (closedBall 0 R),
      ENNReal.ofReal (‖potentialKernel ψ x y‖^p)≤
        ENNReal.ofReal ((potentialSizeConstant d B R)^p)*nearRadial y (3*R) ((1-(d:ℝ))*p) x)
  refine H1.trans ?_
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal ((potentialSizeConstant d B R)^p)*nearRadial y (3*R) ((1-(d:ℝ))*p) x ∂volume :=
      lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
    _ = _ := by
      rw [lintegral_const_mul _ (nearRadial_measurable _ _ _),
        nearRadial_integral _ (by positivity:0<3*R) (by rw [hq];positivity),hq]

/-- Elementary power receiver for the near region; it deliberately
uses the generous factor 2 instead of the optimized convexity factor. -/
lemma power_norm_sub_le {a b:X d} {p:ℝ} (hp:0<p):
    ‖a-b‖^p≤(2*‖a‖)^p+(2*‖b‖)^p := by
  by_cases h:‖a‖≤‖b‖
  · have H:‖a-b‖≤2*‖b‖:=(norm_sub_le a b).trans (by linarith)
    exact (Real.rpow_le_rpow (norm_nonneg _) H hp.le).trans (le_add_of_nonneg_left (by positivity))
  · have H:‖a-b‖≤2*‖a‖:=(norm_sub_le a b).trans (by linarith)
    exact (Real.rpow_le_rpow (norm_nonneg _) H hp.le).trans (le_add_of_nonneg_right (by positivity))

end
end R17
