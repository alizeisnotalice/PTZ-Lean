import R144.ActualCompactMaximum
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

namespace R144.Actual
open MeasureTheory Set Complex Filter
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal
noncomputable section
set_option maxHeartbeats 2000000

section Generic
variable {α:Type*} [MeasurableSpace α]

/-- Domination by both Jordan total variations for a genuine Mathlib
complex measure, not an assumed density field. -/
def complexDom (ν:ComplexMeasure α):Measure α:=ν.re.totalVariation+ν.im.totalVariation

instance complexDom_finite (ν:ComplexMeasure α):IsFiniteMeasure (complexDom ν):=by
  unfold complexDom SignedMeasure.totalVariation
  infer_instance

def complexDensity (ν:ComplexMeasure α):α→ℂ:=ν.rnDeriv (complexDom ν)

lemma complexDensity_integrable (ν:ComplexMeasure α):Integrable (complexDensity ν) (complexDom ν):=
  ComplexMeasure.integrable_rnDeriv _ _

lemma complexDom_re_ac (ν:ComplexMeasure α):
    ν.re ≪ᵥ (complexDom ν).toENNRealVectorMeasure:=by
  rw [SignedMeasure.absolutelyContinuous_ennreal_iff,(_ : (complexDom ν).toENNRealVectorMeasure.ennrealToMeasure=complexDom ν)]
  swap
  · exact MeasureTheory.VectorMeasure.equivMeasure.right_inv _
  exact Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)

lemma complexDom_im_ac (ν:ComplexMeasure α):
    ν.im ≪ᵥ (complexDom ν).toENNRealVectorMeasure:=by
  rw [SignedMeasure.absolutelyContinuous_ennreal_iff,(_ : (complexDom ν).toENNRealVectorMeasure.ennrealToMeasure=complexDom ν)]
  swap
  · exact MeasureTheory.VectorMeasure.equivMeasure.right_inv _
  exact Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)

/-- Actual complex measure equals the RN-density vector measure; both
real and imaginary signed RN theorems are discharged by domination. -/
theorem actual_complex_measure_density (ν:ComplexMeasure α):
    (complexDom ν).withDensityᵥ (complexDensity ν)=ν:=by
  have hr:=SignedMeasure.withDensityᵥ_rnDeriv_eq ν.re (complexDom ν) (complexDom_re_ac ν)
  have hi:=SignedMeasure.withDensityᵥ_rnDeriv_eq ν.im (complexDom ν) (complexDom_im_ac ν)
  ext s hs
  rw [withDensityᵥ_apply (complexDensity_integrable ν) hs]
  apply Complex.ext
  · rw [←RCLike.re_eq_complex_re,←integral_re (complexDensity_integrable ν).integrableOn]
    change (∫ x in s,ν.re.rnDeriv (complexDom ν) x ∂complexDom ν)=ν.re s
    have H:=congrArg (fun c:SignedMeasure α=>c s) hr
    change (complexDom ν).withDensityᵥ (ν.re.rnDeriv (complexDom ν)) s=ν.re s at H
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] at H
    exact H
  · rw [←RCLike.im_eq_complex_im,←integral_im (complexDensity_integrable ν).integrableOn]
    change (∫ x in s,ν.im.rnDeriv (complexDom ν) x ∂complexDom ν)=ν.im s
    have H:=congrArg (fun c:SignedMeasure α=>c s) hi
    change (complexDom ν).withDensityᵥ (ν.im.rnDeriv (complexDom ν)) s=ν.im s at H
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] at H
    exact H

/-- Integration against the canonical density of the actual measure.
The preceding measure identity establishes its interpretation on all
measurable sets. -/
def complexIntegral {V:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ν:ComplexMeasure α) (f:α→V):V:=∫ x,complexDensity ν x•f x ∂complexDom ν

theorem actual_complex_measure_set_integral (ν:ComplexMeasure α) {s:Set α} (hs:MeasurableSet s):
    ∫ x in s,complexDensity ν x ∂complexDom ν=ν s:=by
  rw [←withDensityᵥ_apply (complexDensity_integrable ν) hs,actual_complex_measure_density]

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Exact double integral of actual Hilbert inner products. This avoids
an interchange premise: the inner product is real-linear and continuous
in each of its two variables. -/
theorem actual_double_inner_integral (μ:Measure α) (f:α→V) (hf:Integrable f μ):
    (‖∫ x,f x ∂μ‖^2:ℂ)=∫ x,∫ y,⟪f x,f y⟫_ℂ ∂μ ∂μ:=by
  let p:=∫ x,f x ∂μ
  have h:∀ x,(∫ y,⟪f x,f y⟫_ℂ ∂μ)=⟪f x,p⟫_ℂ:=fun x=>integral_inner hf (f x)
  simp_rw [h]
  have he:(fun x=>⟪f x,p⟫_ℂ)=(fun x=>conj ⟪p,f x⟫_ℂ):=funext fun x=> (inner_conj_symm _ _).symm
  rw [he,integral_conj,integral_inner hf p,inner_self_eq_norm_sq_to_K]
  simp [p]

/-- Genuine Bochner integrability after multiplying an integrable density
by a continuous Hilbert section on a compact domain. -/
lemma compact_density_smul_integrable {X:Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ:Measure X) (g:X→ℂ) (hg:Integrable g μ) (k:X→V) (hk:Continuous k):
    Integrable (fun x=>g x•k x) μ:=by
  obtain ⟨C,hC⟩:=isCompact_univ.bddAbove_image hk.norm.continuousOn
  exact hg.smul_of_top_left (memLp_top_of_bound hk.aestronglyMeasurable C
    (ae_of_all _ fun x=>hC ⟨x,mem_univ _,rfl⟩))

end Generic

section Kernel
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]

def complexRVector {E:Set (Ball H)} (ν:ComplexMeasure E):RealKernelHilbert H:=
  complexIntegral ν (fun z=>rKernelVector z.val)
def complexKVector {E:Set (Ball H)} (ν:ComplexMeasure E):DruryHilbert H:=
  complexIntegral ν (fun z=>kernelVector z.val)

def actualComplexEnergy {E:Set (Ball H)} (ν:ComplexMeasure E) (K0:Ball H→Ball H→ℂ):ℂ:=
  ∫ x:E,∫ y:E,conj (complexDensity ν x)*complexDensity ν y*K0 x.val y.val ∂complexDom ν ∂complexDom ν

theorem actual_complex_R_energy {E:Set (Ball H)} (hE:IsCompact E) (ν:ComplexMeasure E):
    (‖complexRVector ν‖^2:ℂ)=actualComplexEnergy ν RK:=by
  letI:CompactSpace E:=isCompact_iff_compactSpace.mp hE
  have hi:=compact_density_smul_integrable (complexDom ν) (complexDensity ν)
    (complexDensity_integrable ν) (fun z:E=>rKernelVector z.val)
    (rKernelVector_continuous.comp continuous_subtype_val)
  have h:=actual_double_inner_integral (complexDom ν) (fun z:E=>complexDensity ν z•rKernelVector z.val) hi
  unfold complexRVector complexIntegral actualComplexEnergy
  simp_rw [inner_smul_left,inner_smul_right,rKernelVector_inner] at h
  simpa only [mul_left_comm,mul_assoc,mul_comm] using h

theorem actual_complex_K_energy {E:Set (Ball H)} (hE:IsCompact E) (ν:ComplexMeasure E):
    (‖complexKVector ν‖^2:ℂ)=actualComplexEnergy ν (fun x y=>K x.val y.val):=by
  letI:CompactSpace E:=isCompact_iff_compactSpace.mp hE
  have hi:=compact_density_smul_integrable (complexDom ν) (complexDensity ν)
    (complexDensity_integrable ν) (fun z:E=>kernelVector z.val)
    (kernelVector_continuous.comp continuous_subtype_val)
  have h:=actual_double_inner_integral (complexDom ν) (fun z:E=>complexDensity ν z•kernelVector z.val) hi
  unfold complexKVector complexIntegral actualComplexEnergy
  simp_rw [inner_smul_left,inner_smul_right,kernelVector_inner] at h
  simpa only [mul_left_comm,mul_assoc,mul_comm] using h

end Kernel
end
end R144.Actual
