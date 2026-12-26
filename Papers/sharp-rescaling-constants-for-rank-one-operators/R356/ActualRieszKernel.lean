import R356.ActualNormalizedBasis
import R356.Constants
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2000000

def polyVector {d:ℕ} {ι:Type*} [Fintype ι] (P:ι→Space d→ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  (WithLp.equiv 2 (ι→ℝ)).symm (fun i=>P i x)

lemma polyVector_apply {d:ℕ} {ι:Type*} [Fintype ι] (P:ι→Space d→ℝ) (x:Space d) (i:ι):
    polyVector P x i=P i x:=rfl

lemma polyVector_continuous {d:ℕ} {ι:Type*} [Fintype ι] {P:ι→Space d→ℝ} (hP:∀ i,Continuous (P i)):
    Continuous (polyVector P):=by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)).symm.continuous.comp (continuous_pi hP)

lemma polyVector_scale {d k:ℕ} {ι:Type*} [Fintype ι] {P:ι→Space d→ℝ} (hP:∀ i,SphereHom k (P i))
    {r:ℝ} (hr:0<r) (x:Space d):polyVector P (r • x)=r^k • polyVector P x:=by
  apply PiLp.ext;intro i
  exact (hP i).scale r hr x

def higherKernel {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  (R356.kernelConst d k / ‖x‖^(d+k)) • polyVector P x

lemma higherKernel_apply {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (x:Space d) (i:ι):
    higherKernel k P x i=R356.kernelConst d k*P i x/‖x‖^(d+k):=by
  unfold higherKernel
  change R356.kernelConst d k/‖x‖^(d+k)*P i x=_
  ring

lemma higherKernel_measurable {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) {P:ι→Space d→ℝ}
    (hP:∀ i,Continuous (P i)):Measurable (higherKernel k P):=
  ((measurable_const.div (continuous_norm.pow _).measurable).smul (polyVector_continuous hP).measurable)

lemma higherKernel_continuousAt {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) {P:ι→Space d→ℝ}
    (hP:∀ i,Continuous (P i)) {x:Space d} (hx:x≠0):
    ContinuousAt (higherKernel k P) x:=
  (continuousAt_const.div (continuous_norm.pow _).continuousAt (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).smul
    (polyVector_continuous hP).continuousAt

lemma higherKernel_norm_polar {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0<d) (hk:0<k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHom k (P i)) {r:ℝ} (hr:0<r) (u:UnitSphere d):
    ‖higherKernel k P (r • u.1)‖=R356.kernelConst d k*‖polyVector P u.1‖/r^d:=by
  unfold higherKernel
  rw [norm_smul,polyVector_scale hP hr,norm_smul,norm_smul,sphere_unit_norm]
  simp only [Real.norm_eq_abs,abs_of_pos hr,mul_one]
  rw [abs_of_nonneg (div_nonneg (R356.kernelConst_pos hd hk).le (pow_nonneg hr.le _)),
    abs_of_nonneg (pow_nonneg hr.le _),pow_add]
  field_simp [hr.ne']
  ring

lemma actual_area_eq_constant {d:ℕ} (hd:0<d):R248.Actual.sphereArea d=R356.sphereArea d:=by
  unfold R356.sphereArea
  rw [sphereArea_gamma hd,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul Real.pi_pos.le]
  congr 2
  ring

lemma actual_kernel_const_area {d k:ℕ} (hd:0<d) (hk:0<k):
    R356.kernelConst d k*R248.Actual.sphereArea d/d=R356.weakLowerBound d k:=by
  rw [actual_area_eq_constant hd,R356.kernelConst_mul_sphereArea_div_d hd hk]

lemma actual_normalized_vector_norm {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d):
    ‖polyVector (harmY b) u.1‖=1:=by
  rw [EuclideanSpace.norm_eq]
  simp_rw [polyVector_apply,Real.norm_eq_abs,sq_abs,harmY_addition hd b u,Real.sqrt_one]

#print axioms actual_normalized_vector_norm
end
end R356.Actual
