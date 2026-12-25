import R17.LipschitzIBP

namespace R17
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {d:ℕ}

lemma bounded_lipschitz_mul {f g:X d→ℝ} {Kf Kg F G:ℝ≥0}
    (hf:LipschitzWith Kf f) (hg:LipschitzWith Kg g)
    (hF:∀ x,‖f x‖≤F) (hG:∀ x,‖g x‖≤G) :
    LipschitzWith (F*Kg+G*Kf) (fun x=>f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have he : f x*g x-f y*g y=f x*(g x-g y)+g y*(f x-f y) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,←Real.norm_eq_abs (f x),←Real.norm_eq_abs (g y)]
  have ha:=hf.dist_le_mul x y
  have hb:=hg.dist_le_mul x y
  rw [Real.dist_eq] at ha hb
  have h1:=mul_le_mul (hF x) hb (abs_nonneg _) F.coe_nonneg
  have h2:=mul_le_mul (hG y) ha (abs_nonneg _) G.coe_nonneg
  push_cast
  nlinarith

lemma integrable_of_compact_support_bounded {f:X d→ℝ}
    (hm:AEStronglyMeasurable f volume) (hS:HasCompactSupport f)
    {B:ℝ} (hB:0≤B) (hb:∀ x,‖f x‖≤B):Integrable f volume := by
  have hI : Integrable ((tsupport f).indicator (fun _=>B)) volume := by
    rw [integrable_indicator_iff (show MeasurableSet (tsupport f) from isClosed_closure.measurableSet)]
    exact integrableOn_const hS.measure_lt_top.ne
  apply hI.mono' hm
  apply Eventually.of_forall
  intro x
  by_cases hx:x∈tsupport f
  · simpa [indicator_of_mem hx] using hb x
  · rw [indicator_of_notMem hx]
    have hz : f x=0 := by
      by_contra hn
      exact hx (subset_tsupport f hn)
    simp [hz]

lemma directional_derivative_norm_bound {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (v x:X d):
    ‖fderiv ℝ f x v‖≤(K:ℝ)*‖v‖ :=
  ((fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

/-- Actual Lipschitz integration by parts for an arbitrary global bounded
Lipschitz probability weight and compactly supported Lipschitz increment.
This is the nonsmooth product identity in source Eq.(5.8). -/
theorem lipschitz_product_IBP {f g:X d→ℝ} {Kf Kg F G:ℝ≥0}
    (hf:LipschitzWith Kf f) (hg:LipschitzWith Kg g)
    (hF:∀ x,‖f x‖≤F) (hG:∀ x,‖g x‖≤G)
    (hS:HasCompactSupport g) (v:X d):
    (∫ x,f x*(fderiv ℝ g x v) ∂volume)=
      -(∫ x,g x*(fderiv ℝ f x v) ∂volume) := by
  have hder (h:X d→ℝ) : Measurable (fun x=>fderiv ℝ h x v) :=
    measurable_fderiv_apply_const ℝ h v
  have hSg' : HasCompactSupport (fun x=>fderiv ℝ g x v) := hS.fderiv_apply (𝕜:=ℝ) v
  have h1 : Integrable (fun x=>f x*(fderiv ℝ g x v)) volume := by
    apply integrable_of_compact_support_bounded
      (hf.continuous.measurable.mul (hder g)).aestronglyMeasurable
      hSg'.mul_left (B:=(F:ℝ)*((Kg:ℝ)*‖v‖)) (by positivity)
    intro x
    rw [norm_mul]
    exact mul_le_mul (hF x) (directional_derivative_norm_bound hg v x)
      (norm_nonneg _) F.coe_nonneg
  have h2 : Integrable (fun x=>g x*(fderiv ℝ f x v)) volume := by
    apply integrable_of_compact_support_bounded
      (hg.continuous.measurable.mul (hder f)).aestronglyMeasurable
      hS.mul_right (B:=(G:ℝ)*((Kf:ℝ)*‖v‖)) (by positivity)
    intro x
    rw [norm_mul]
    exact mul_le_mul (hG x) (directional_derivative_norm_bound hf v x)
      (norm_nonneg _) G.coe_nonneg
  have hP : (fun x=>fderiv ℝ (fun y=>f y*g y) x v)=ᵐ[volume]
      (fun x=>f x*(fderiv ℝ g x v)+g x*(fderiv ℝ f x v)) := by
    filter_upwards [hf.ae_differentiableAt (μ:=volume),hg.ae_differentiableAt (μ:=volume)] with x hx hy
    rw [(hx.hasFDerivAt.mul hy.hasFDerivAt).fderiv]
    simp
  have h0:=integral_fderiv_zero_lipschitz
    (bounded_lipschitz_mul hf hg hF hG) hS.mul_left v
  rw [integral_congr_ae hP,integral_add h1 h2] at h0
  linarith

end
end R17
