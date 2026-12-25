import R210.ActualRotatingConvolution
import R210.ActualSpectrumConvolution
import R210.ActualLpTools
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma kernelP_integrable {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ):Integrable (kernelP lam mu θ):=by
  have H:Integrable (fun x=>kernelP lam mu θ (shiftLinear lam mu θ x)):=by
    simp_rw [kernelP_change hlam hmu θ]
    exact weight_integrable.const_mul _
  have H':Integrable (kernelP lam mu θ) (Measure.map (shiftLinear lam mu θ) volume):=
    (integrable_map_measure (kernelP_continuous hlam hmu θ).aestronglyMeasurable
      (shiftLinear lam mu θ).continuous_of_finiteDimensional.measurable.aemeasurable).mpr H
  rw [shiftLinear_map hlam hmu θ,integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hlam hmu)) ENNReal.ofReal_ne_top] at H'
  exact H'

lemma kernelP_nonneg {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ) (z:Plane):0≤kernelP lam mu θ z:=by
  unfold kernelP
  positivity

lemma kernelP_even (lam mu θ:ℝ) (z:Plane):kernelP lam mu θ (-z)=kernelP lam mu θ z:=by
  unfold kernelP coord tac
  have h1:-(z 0)*Real.cos θ+-(z 1)*Real.sin θ= -(z 0*Real.cos θ+z 1*Real.sin θ):=by ring
  have h2:-(-z 0)*Real.sin θ+-z 1*Real.cos θ= -(-(z 0)*Real.sin θ+z 1*Real.cos θ):=by ring
  simp only [PiLp.neg_apply,h1,h2,abs_neg]

lemma kernelP_Cauchy {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ)
    {g:Plane→ℝ} (hg:Measurable g) {B:ℝ} (hB:∀ x,0≤g x∧g x≤B):
    (∫ z,kernelP lam mu θ z*g z)^2 ≤ (∫ z,weight z)*(∫ z,kernelP lam mu θ z*g z^2):=by
  rw [kernelP_integral_change hlam hmu θ g hg,
    kernelP_integral_change hlam hmu θ (fun z=>g z^2) (hg.pow_const 2)]
  exact weighted_Cauchy (hg.comp (shiftLinear lam mu θ).continuous_of_finiteDimensional.measurable) (fun z=>hB _)

def positiveConv (p g:Plane→ℝ) (x:Plane):ℝ:=∫ z,p z*g (x-z)

lemma smooth_kernel_bound_actual {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (θ:ℝ) (a s:Spectrum) {C:ℝ} (hC:0≤C)
    (hk:∀ z,‖a.inverse z‖≤C*kernelP lam mu θ z) (x:Plane):
    ‖(s.apply a.symbol).inverse x‖^2≤(C^2*∫ z,weight z)*positiveConv (kernelP lam mu θ) (fun y=>‖s.inverse y‖^2) x:=by
  have hP:=kernelP_integrable hlam hmu θ
  have hK:Integrable a.inverse:=(hP.const_mul C).mono' a.inverse_continuous.aestronglyMeasurable (Eventually.of_forall hk)
  rw [Spectrum.inverse_apply_convolution a s hK]
  let g:Plane→ℝ:=fun z=>‖s.inverse (x-z)‖
  have hg:Measurable g:=((s.inverse_continuous.comp (continuous_const.sub continuous_id)).norm).measurable
  let B:=∫ ξ,‖s ξ‖
  have hg0:∀ z,0≤g z∧g z≤B:=fun z=>⟨norm_nonneg _,s.inverse_bound _⟩
  have hi:Integrable (fun z=>kernelP lam mu θ z*g z):=by
    apply (hP.mul_const B).mono' ((kernelP_continuous hlam hmu θ).measurable.mul hg).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (kernelP_nonneg hlam hmu θ z) (hg0 z).1)]
    exact mul_le_mul_of_nonneg_left (hg0 z).2 (kernelP_nonneg hlam hmu θ z)
  have hpt:‖∫ z,a.inverse z*s.inverse (x-z)‖≤C*(∫ z,kernelP lam mu θ z*g z):=by
    rw [←integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.const_mul C)
    filter_upwards with z
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hk z) (norm_nonneg _)).trans_eq (by unfold g;ring)
  have H:=kernelP_Cauchy hlam hmu θ hg hg0
  have hSq:=pow_le_pow_left₀ (norm_nonneg _) hpt 2
  rw [mul_pow] at hSq
  refine hSq.trans ?_
  calc
    _ ≤ C^2*((∫ z,weight z)*(∫ z,kernelP lam mu θ z*g z^2)):=mul_le_mul_of_nonneg_left H (sq_nonneg _)
    _ = _:=by unfold g positiveConv;ring

end
end R210.Actual
