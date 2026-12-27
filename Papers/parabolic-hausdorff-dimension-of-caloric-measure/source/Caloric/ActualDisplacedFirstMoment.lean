import Caloric.ActualReleaseError

/-! Literal first moment lost when displacing the exterior Gaussian
ray. The change of variable gives ∫ min(z,d) g_h(z) ≤ d/2, not an
assumed first-order approximation. This yields the original far-age
comparison of the actual displaced and adjacent exterior responses. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral

lemma actual_releaseGaussian_integrable {h:ℝ≥0} (hh:0<h) : Integrable (releaseGaussian (h:ℝ)) := by
  exact (integrable_gaussianPDFReal 0 (2*h)).congr (ae_of_all _ fun z=>(releaseGaussian_actual_pdf hh z).symm)

lemma actual_releaseGaussian_positive_half_real {h:ℝ≥0} (hh:0<h) :
    (∫ z in Ioi (0:ℝ),releaseGaussian (h:ℝ) z)=1/2 := by
  have hI := (actual_releaseGaussian_integrable hh).integrableOn (s:=Ioi (0:ℝ))
  have hz : (∫⁻z in Ioi (0:ℝ),ENNReal.ofReal (releaseGaussian (h:ℝ) z))=1/2 := by
    rw [←exteriorReleaseFlux_mass _ 0,exteriorReleaseFlux_adjacent_mass hh]
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (releaseGaussian_nonneg _))] at hz
  have hPos : 0≤∫ z in Ioi (0:ℝ),releaseGaussian (h:ℝ) z := integral_nonneg fun z=>releaseGaussian_nonneg _ _
  have H:=congrArg ENNReal.toReal hz
  rw [ENNReal.toReal_ofReal hPos] at H
  norm_num at H
  exact H

lemma actual_releaseGaussian_positive_moment_integrable {h:ℝ≥0} (hh:0<h) :
    IntegrableOn (fun z=>z*releaseGaussian (h:ℝ) z) (Ioi (0:ℝ)) := by
  let a := 1/(4*(h:ℝ))
  have ha:0<a := by unfold a;positivity
  let f (z:ℝ) := z*exp (-a*z^2)
  have hF : (∫ z in Ioi (0:ℝ),f z)=1/(2*a) := positive_gaussian_first_moment ha
  have hI : IntegrableOn f (Ioi (0:ℝ)) := by
    by_contra h
    rw [integral_undef h] at hF
    have h0:0<1/(2*a) := by positivity
    linarith
  have he (z:ℝ):z*releaseGaussian (h:ℝ) z=(√(4*π*(h:ℝ)))⁻¹*f z := by unfold f a releaseGaussian;ring
  simp_rw [he]
  exact hI.const_mul _

lemma actual_displaced_moment_integrable {h:ℝ≥0} (hh:0<h) {d:ℝ} (hd:0≤d) :
    IntegrableOn (fun z=>z*releaseGaussian (h:ℝ) (z+d)) (Ioi (0:ℝ)) := by
  have hI:=actual_releaseGaussian_positive_moment_integrable hh
  have hM:Measurable (fun z:ℝ=>z*releaseGaussian (h:ℝ) (z+d)) := by unfold releaseGaussian;fun_prop
  apply hI.mono' hM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hz.le (releaseGaussian_nonneg _ _))]
  exact mul_le_mul_of_nonneg_left (releaseGaussian_displace_mono hh hz.le hd) hz.le

/-- Exact ∫_0^∞ z(g(z)−g(z+d)) = ∫_0^∞ min(z,d)g(z). -/
theorem actual_displaced_gaussian_moment_identity {h:ℝ≥0} (hh:0<h) {d:ℝ} (hd:0≤d) :
    (∫ z in Ioi (0:ℝ),z*(releaseGaussian (h:ℝ) z-releaseGaussian (h:ℝ) (z+d)))=
      ∫ z in Ioi (0:ℝ),min z d*releaseGaussian (h:ℝ) z := by
  let g := releaseGaussian (h:ℝ)
  let f (z:ℝ) := z*g z
  let u (z:ℝ) := z*g (z+d)
  let v (z:ℝ) := max 0 (z-d)*g z
  have hI := actual_releaseGaussian_positive_moment_integrable hh
  have hU := actual_displaced_moment_integrable hh hd
  have hf : IntegrableOn f (Ioi 0) := hI
  have hu : IntegrableOn u (Ioi 0) := hU
  have hv : IntegrableOn v (Ioi 0) := by
    have hM:Measurable v := by unfold v g releaseGaussian;fun_prop
    apply hf.mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_max_left _ _) (releaseGaussian_nonneg _ _))]
    apply mul_le_mul_of_nonneg_right (max_le hz.le (by linarith)) (releaseGaussian_nonneg _ _)
  have hShift : (∫ z in Ioi 0,u z)=∫ z in Ioi d,(z-d)*g z := by
    let V (z:ℝ) := (z-d)*g z
    have hV : Measurable V := by unfold V g releaseGaussian;fun_prop
    have hm := measurePreserving_add_left (volume:Measure ℝ) d
    have hSet : (fun z:ℝ=>d+z) ⁻¹' Ioi d=Ioi 0 := by ext z;simp
    have huEq : u=(fun z=>V (d+z)) := by funext z;unfold u V;rw [show d+z-d=z by ring,add_comm d z]
    rw [huEq,←hSet,←integral_map hm.measurable.aemeasurable hV.aestronglyMeasurable,
      ←Measure.restrict_map hm.measurable measurableSet_Ioi,hm.map_eq]
  have hSplit : (∫ z in Ioi (0:ℝ),v z)=∫ z in Ioi d,(z-d)*g z := by
    have hEq : v=(Ioi d).indicator (fun z=>(z-d)*g z) := by
      funext z
      by_cases hz:d<z
      · simp [v,hz,max_eq_right (sub_nonneg.2 hz.le)]
      · simp [v,hz,max_eq_left (sub_nonpos.2 (le_of_not_gt hz))]
    rw [hEq,MeasureTheory.integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hd)]
  have hPeq : EqOn (fun z=>z*(g z-g (z+d))) (fun z=>f z-u z) (Ioi 0) := by
    intro z hz;unfold f u;ring
  change (∫z in Ioi 0,z*(g z-g (z+d)))=∫z in Ioi 0,min z d*g z
  rw [setIntegral_congr_fun measurableSet_Ioi hPeq,integral_sub hf hu,hShift,←hSplit,←integral_sub hf hv]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  by_cases hh:z≤d
  · simp [f,v,max_eq_left (sub_nonpos.2 hh),min_eq_left hh]
  · simp [f,v,max_eq_right (sub_nonneg.2 (le_of_not_ge hh)),min_eq_right (le_of_not_ge hh)]
    ring

theorem actual_displaced_gaussian_moment_bound {h:ℝ≥0} (hh:0<h) {d:ℝ} (hd:0≤d) :
    (∫ z in Ioi (0:ℝ),z*(releaseGaussian (h:ℝ) z-releaseGaussian (h:ℝ) (z+d)))≤d/2 := by
  rw [actual_displaced_gaussian_moment_identity hh hd]
  let g := releaseGaussian (h:ℝ)
  let f (z:ℝ) := min z d*g z
  have hG := (actual_releaseGaussian_integrable hh).integrableOn (s:=Ioi (0:ℝ))
  have hD := hG.const_mul d
  have hI : IntegrableOn f (Ioi 0) := by
    have hM:Measurable f := by unfold f g releaseGaussian;fun_prop
    apply hD.mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_min hz.le hd) (releaseGaussian_nonneg _ _))]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (releaseGaussian_nonneg _ _)
  have h := integral_mono_ae hI hD (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (releaseGaussian_nonneg _ _))
  rw [MeasureTheory.integral_const_mul,actual_releaseGaussian_positive_half_real hh] at h
  simpa [f,g,div_eq_mul_inv] using h

end Caloric.Actual
