import R136.BVDensityPolar
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Gradient.Basic
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000

lemma bv_gradient_measurable {d:ℕ} (f:BVSpace d→ℝ):Measurable (gradient f):=by
  unfold gradient
  exact ((InnerProductSpace.toDual ℝ (BVSpace d)).symm.continuous.measurable).comp (measurable_fderiv ℝ f)

lemma bv_gradient_norm {d:ℕ} (f:BVSpace d→ℝ) (x:BVSpace d):
    ‖gradient f x‖=‖fderiv ℝ f x‖:=by
  exact (InnerProductSpace.toDual ℝ (BVSpace d)).symm.norm_map _

lemma bv_gradient_inner {d:ℕ} (f:BVSpace d→ℝ) (x v:BVSpace d):
    @inner ℝ _ _ (gradient f x) v=fderiv ℝ f x v:=
  InnerProductSpace.toDual_symm_apply

lemma bv_gradient_compact_integrable {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0}
    (hL:LipschitzWith C f) (hK:HasCompactSupport f):Integrable (gradient f) volume:=by
  have hK':HasCompactSupport (gradient f):=by
    apply hK.fderiv ℝ |>.mono
    intro x hx
    change gradient f x≠0 at hx
    change fderiv ℝ f x≠0
    intro hz
    apply hx
    unfold gradient
    rw [hz,map_zero]
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport (gradient f))).mp
  letI:IsFiniteMeasure (volume.restrict (tsupport (gradient f))):=isFiniteMeasure_restrict.mpr hK'.measure_lt_top.ne
  apply (integrable_const (C:ℝ)).mono'
    (bv_gradient_measurable f).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [bv_gradient_norm]
  exact norm_fderiv_le_of_lipschitz ℝ hL

lemma bv_lipschitz_ibp {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0} (hL:LipschitzWith C f)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (v:BVSpace d):
    -(∫ x,f x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (gradient f x) v:=by
  obtain ⟨D,hD⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by norm_num)
  have H:=hL.integral_lineDeriv_mul_eq (μ:=volume) hD hK v
  have H1:(∫ x,lineDeriv ℝ f x v*φ x)=∫ x,φ x*@inner ℝ _ _ (gradient f x) v:=by
    apply integral_congr_ae
    filter_upwards [hL.ae_differentiableAt (μ:=volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv,bv_gradient_inner,mul_comm]
  have H2:(∫ x,lineDeriv ℝ φ x (-v)*f x)= -(∫ x,f x*fderiv ℝ φ x v):=by
    simp_rw [(hφ.differentiable (by norm_num) _).lineDeriv_eq_fderiv,map_neg,neg_mul,mul_comm _ (f _),integral_neg]
  exact H2.symm.trans (H.symm.trans H1)

/-- A genuine compactly supported Lipschitz function carries only the
Lebesgue absolutely continuous gradient, by Rademacher and exact IBP. -/
def compactLipschitzPolar {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0}
    (hL:LipschitzWith C f) (hK:HasCompactSupport f):PolarGradient univ f:=
  densityPolar volume (gradient f) (bv_gradient_measurable f) (bv_gradient_compact_integrable hL hK)
    (fun φ hφ hφK v=>bv_lipschitz_ibp hL φ hφ hφK v)

lemma compactLipschitzPolar_ac {d:ℕ} {f:BVSpace d→ℝ} {C:ℝ≥0}
    (hL:LipschitzWith C f) (hK:HasCompactSupport f):(compactLipschitzPolar hL hK).mass≪volume:=
  withDensity_absolutelyContinuous _ _

end
end R136
