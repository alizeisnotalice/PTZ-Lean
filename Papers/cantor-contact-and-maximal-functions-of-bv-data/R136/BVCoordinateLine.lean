import R136.BVCoordinateFubini
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def coordinateLine {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):BVSpace (n+1):=
  (coordSplit i).symm (t,z)

lemma coordinateLine_same {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):
    coordinateLine i z t i=t:=by
  change (i.insertNth (α:=fun _=>ℝ) t z) i=t
  exact i.insertNth_apply_same (α:=fun _=>ℝ) t z

lemma coordinateLine_other {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ) (j:Fin n):
    coordinateLine i z t (i.succAbove j)=z j:=by
  change (i.insertNth (α:=fun _=>ℝ) t z) (i.succAbove j)=z j
  exact i.insertNth_apply_succAbove (α:=fun _=>ℝ) t z j

lemma coordinateLine_affine {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):
    coordinateLine i z t=coordinateLine i z 0+t • EuclideanSpace.single i (1:ℝ):=by
  ext j
  refine Fin.succAboveCases i ?_ (fun k=>?_) j
  · simp [coordinateLine_same,EuclideanSpace.single_apply]
  · simp [coordinateLine_other,EuclideanSpace.single_apply,Fin.succAbove_ne i _]

lemma coordinateLine_deriv {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):
    HasDerivAt (coordinateLine i z) (EuclideanSpace.single i 1:BVSpace (n+1)) t:=by
  rw [show coordinateLine i z=(fun t=>coordinateLine i z 0+t • EuclideanSpace.single i (1:ℝ)) from funext (coordinateLine_affine i z)]
  simpa using (((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1:ℝ))).const_add (coordinateLine i z 0))

lemma coordinateLine_test_deriv {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ)
    {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ 1 φ) (t:ℝ):
    HasDerivAt (fun s=>φ (coordinateLine i z s)) (fderiv ℝ φ (coordinateLine i z t) (EuclideanSpace.single i 1)) t:=
  ((hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (coordinateLine_deriv i z t))

lemma coordinateLine_test_FTC {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ)
    {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ 1 φ) {a b:ℝ} (hab:a≤b):
    (∫ t in Ioo a b,fderiv ℝ φ (coordinateLine i z t) (EuclideanSpace.single i 1))=
      φ (coordinateLine i z b)-φ (coordinateLine i z a):=by
  have hC:Continuous (fun t=>fderiv ℝ φ (coordinateLine i z t) (EuclideanSpace.single i 1)):=by
    have hline:Continuous (coordinateLine i z):=by
      rw [show coordinateLine i z=(fun t=>coordinateLine i z 0+t • EuclideanSpace.single i (1:ℝ)) from funext (coordinateLine_affine i z)]
      fun_prop
    exact ((hφ.continuous_fderiv (by norm_num)).comp hline).clm_apply continuous_const
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>coordinateLine_test_deriv i z hφ t)
    (hC.intervalIntegrable a b)

end
end R136
