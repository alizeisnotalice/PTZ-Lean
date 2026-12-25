import R136.BVDensityPolar
import R136.SmoothTestIBP
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma pullPolar_measurable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (μ:Measure (BVSpace d)):Measurable (pullPolar G μ):=
  (Measure.measurable_rnDeriv G.mass μ).ennreal_toReal.smul G.polar_measurable

lemma pullPolar_inner_test {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (ha:G.mass≪μ)
    (φ:BVSpace d→ℝ) (v:BVSpace d):
    (∫ x,φ x*@inner ℝ _ _ (pullPolar G μ x) v ∂μ)=
      ∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H:=integral_rnDeriv_smul ha (f:=fun x=>φ x*@inner ℝ _ _ (G.polar x) v)
  change (∫ x,(G.mass.rnDeriv μ x).toReal • (φ x*@inner ℝ _ _ (G.polar x) v) ∂μ)=_ at H
  rw [←H]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change φ x*@inner ℝ _ _ (pullPolar G μ x) v=(G.mass.rnDeriv μ x).toReal • (φ x*@inner ℝ _ _ (G.polar x) v)
  rw [pullPolar,real_inner_smul_left,smul_eq_mul,mul_left_comm]

lemma pullPolar_inner_test_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (ha:G.mass≪μ)
    (φ:BVSpace d→ℝ) (hφ:Continuous φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>φ x*@inner ℝ _ _ (pullPolar G μ x) v) μ:=by
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuous hφ
  apply ((pullPolar_integrable G μ ha).norm.const_mul (C*‖v‖)).mono'
    (hφ.aestronglyMeasurable.mul ((pullPolar_measurable G μ).aestronglyMeasurable.inner aestronglyMeasurable_const))
  apply Eventually.of_forall
  intro x
  change ‖φ x*@inner ℝ _ _ (pullPolar G μ x) v‖ ≤ C*‖v‖*‖pullPolar G μ x‖
  rw [Real.norm_eq_abs,abs_mul,←Real.norm_eq_abs]
  calc
    _ ≤ C*|@inner ℝ _ _ (pullPolar G μ x) v|:=mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
    _ ≤ C*(‖pullPolar G μ x‖*‖v‖):=mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (le_trans (norm_nonneg _) (hC x))
    _ = C*‖v‖*‖pullPolar G μ x‖:=by ring

def differenceDensity {d:ℕ} {u w:BVSpace d→ℝ} (G:PolarGradient univ u) (H:PolarGradient univ w)
    (x:BVSpace d):BVSpace d:=pullPolar G (G.mass+H.mass) x-pullPolar H (G.mass+H.mass) x

def differencePolar {d:ℕ} {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u) (H:PolarGradient univ w):PolarGradient univ (fun x=>u x-w x):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let μ:=G.mass+H.mass
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hG:G.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  refine densityPolar μ (differenceDensity G H)
    ((pullPolar_measurable G μ).sub (pullPolar_measurable H μ))
    ((pullPolar_integrable G μ hG).sub (pullPolar_integrable H μ hH)) ?_
  intro φ hφ hK v
  change -(∫ x,(u x-w x)*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (pullPolar G μ x-pullPolar H μ x) v ∂μ
  simp_rw [sub_mul,inner_sub_left,mul_sub]
  rw [integral_sub (local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hK v)
    (local_test_product_integrable hw φ (hφ.of_le (by norm_num)) hK v),
    integral_sub (pullPolar_inner_test_integrable G μ hG φ hφ.continuous hK v)
      (pullPolar_inner_test_integrable H μ hH φ hφ.continuous hK v),
    pullPolar_inner_test G μ hG φ v,pullPolar_inner_test H μ hH φ v,
    ←G.ibp φ hφ hK (subset_univ _) v,←H.ibp φ hφ hK (subset_univ _) v]
  ring

end
end R136
