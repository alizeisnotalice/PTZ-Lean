import R136.BVCompactness
import R136.AffineVolume
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def rescaleHomeo {d:ℕ} (c:BVSpace d) (r:ℝ) (hr:r≠0):BVSpace d ≃ₜ BVSpace d:=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft c)

lemma rescaleHomeo_apply {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:r≠0):
    rescaleHomeo c r hr x=c+r•x:=rfl
lemma rescaleHomeo_symm_apply {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:r≠0):
    (rescaleHomeo c r hr).symm x=r⁻¹•(x-c):=by
  change (Homeomorph.smulOfNeZero r hr).symm ((Homeomorph.addLeft c).symm x)=_
  rw [Homeomorph.smulOfNeZero_symm_apply]
  change r⁻¹•(-c+x)=_
  congr 1
  abel

lemma rescaleHomeo_map_volume {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0<r):
    Measure.map (rescaleHomeo c r hr.ne') volume=(ENNReal.ofReal (r^d))⁻¹ • volume:=by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (rescaleHomeo c r hr.ne').continuous.measurable hS,Measure.smul_apply,smul_eq_mul]
  exact affine_preimage_volume c r hr S

lemma affine_integral {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0<r) (f:BVSpace d→ℝ):
    (∫ x,f (rescaleHomeo c r hr.ne' x))=(r^d)⁻¹*(∫ x,f x):=by
  calc
    _ = ∫ x,f x ∂Measure.map (rescaleHomeo c r hr.ne') volume := (integral_map_equiv (rescaleHomeo c r hr.ne').toMeasurableEquiv f).symm
    _ = _ := by rw [rescaleHomeo_map_volume c hr,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (pow_nonneg hr.le d),smul_eq_mul]

lemma affine_localIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c:BVSpace d) {r:ℝ} (hr:0<r):LocallyIntegrable (fun x=>u (rescaleHomeo c r hr.ne' x)) volume:=by
  apply (locallyIntegrable_map_homeomorph (rescaleHomeo c r hr.ne')).mp
  rw [rescaleHomeo_map_volume c hr]
  intro x
  obtain ⟨S,hS,hI⟩:=hu x
  refine ⟨S,hS,?_⟩
  unfold IntegrableOn at *
  rw [Measure.restrict_smul]
  exact hI.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr d)))

lemma rescale_pull_test {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0<r) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun y=>φ ((rescaleHomeo c r hr.ne').symm y)):=by
  simp_rw [rescaleHomeo_symm_apply]
  exact hφ.comp (by fun_prop)

lemma rescale_pull_test_deriv {d:ℕ} (c y v:BVSpace d) {r:ℝ} (hr:0<r) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ):
    fderiv ℝ (fun y=>φ ((rescaleHomeo c r hr.ne').symm y)) y v=
      r⁻¹*fderiv ℝ φ ((rescaleHomeo c r hr.ne').symm y) v:=by
  simp_rw [rescaleHomeo_symm_apply]
  have H:=((hφ.differentiable (by norm_num) (r⁻¹•(y-c))).hasFDerivAt.comp y
    (((hasFDerivAt_id y).sub (hasFDerivAt_const c y)).const_smul r⁻¹))
  change fderiv ℝ (φ ∘ fun y=>r⁻¹•(y-c)) y v=_
  change (fderiv ℝ (φ ∘ fun y=>r⁻¹•(_root_.id y-c)) y) v=_
  rw [H.fderiv]
  simp

lemma rescale_pull_test_support {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0<r) (φ:BVSpace d→ℝ)
    (hK:HasCompactSupport φ):HasCompactSupport (fun y=>φ ((rescaleHomeo c r hr.ne').symm y)):=by
  exact hK.comp_homeomorph (rescaleHomeo c r hr.ne').symm

lemma integral_test_deriv_zero {d:ℕ} (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    (∫ x,fderiv ℝ φ x v)=0:=by
  have H:=smooth_test_ibp (f:=fun _=>1) (by fun_prop) (hφ.of_le (by norm_num)) hK v
  simpa using H

end
end R136
