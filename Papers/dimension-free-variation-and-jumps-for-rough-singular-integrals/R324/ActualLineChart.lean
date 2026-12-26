import R324.ActualHeatSquareSequenceLp
import R17.ActualStrongMax
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
namespace R324
open MeasureTheory Set Filter Real Complex Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000

def realLineIso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toLinearEquiv:=(LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.symm
  norm_map' r:=by
    rw [EuclideanSpace.norm_eq]
    simp [LinearEquiv.funUnique,EuclideanSpace.equiv]
    rw [Real.sqrt_sq_eq_abs]
    rfl
lemma realLineIso_zero_coord (t:ℝ):realLineIso t 0=t:=rfl
lemma realLineIso_measurePreserving:MeasurePreserving realLineIso volume volume:=realLineIso.measurePreserving

def complexCircleRotation (z:Circle):ℂ ≃ₗᵢ[ℝ] ℂ:=by
  letI : Fact (Module.finrank ℝ ℂ=2):=⟨Complex.finrank_real_complex⟩
  exact Complex.orientation.rotation ((z:ℂ).arg:Real.Angle)
lemma complexCircleRotation_apply (z:Circle)(w:ℂ):complexCircleRotation z w=(z:ℂ)*w:=by
  unfold complexCircleRotation
  rw [Complex.rotation]
  congr 1
  rw [Real.Angle.toCircle_coe,Circle.exp_arg]
def circleLineChart (z:Circle):ℝ×ℝ ≃ᵐ Plane:=
  (Complex.measurableEquivRealProd.symm.trans (complexCircleRotation z).toMeasurableEquiv).trans
    Complex.orthonormalBasisOneI.repr.toMeasurableEquiv
lemma circleLineChart_preserving (z:Circle):MeasurePreserving (circleLineChart z) (volume.prod volume) volume:=by
  exact (Complex.orthonormalBasisOneI.repr.measurePreserving.comp
    ((complexCircleRotation z).measurePreserving.comp (Complex.volume_preserving_equiv_real_prod.symm _)))
lemma circleLineChart_eq (z:Circle)(u v:ℝ):
    circleLineChart z (u,v)=Complex.orthonormalBasisOneI.repr ((z:ℂ)*((u:ℂ)+(v:ℂ)*Complex.I)):=by
  change Complex.orthonormalBasisOneI.repr (complexCircleRotation z (Complex.measurableEquivRealProd.symm (u,v)))=_
  rw [complexCircleRotation_apply]
  have he:Complex.measurableEquivRealProd.symm (u,v)=(u:ℂ)+(v:ℂ)*Complex.I:=by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  rw [he]
lemma euclideanCircle_repr (z:Circle):euclideanCircle z=Complex.orthonormalBasisOneI.repr z:=by
  unfold euclideanCircle
  rw [Complex.orthonormalBasisOneI_repr_apply]
  rfl
lemma circleLineChart_add (z:Circle)(u v t:ℝ):
    circleLineChart z (u+t,v)=circleLineChart z (u,v)+t•euclideanCircle z:=by
  rw [circleLineChart_eq,circleLineChart_eq,euclideanCircle_repr,←map_smul,←map_add]
  congr 1
  push_cast
  rw [Complex.real_smul]
  ring
lemma circleLineChart_sub (z:Circle)(u v t:ℝ):
    circleLineChart z (u-t,v)=circleLineChart z (u,v)-t•euclideanCircle z:=by
  rw [sub_eq_add_neg,circleLineChart_add,neg_smul,sub_eq_add_neg]

lemma realLineIso_ball (x:ℝ){r:ℝ}(hr:0<r):
    realLineIso ⁻¹' Metric.ball (realLineIso x) r=Ioo (x-r) (x+r):=by
  ext y
  change dist (realLineIso y) (realLineIso x)<r ↔ _
  rw [realLineIso.isometry.dist_eq,Real.dist_eq,abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
lemma realLineIso_ball_volume (x:ℝ){r:ℝ}(hr:0<r):
    volume (Metric.ball (realLineIso x) r)=ENNReal.ofReal (2*r):=by
  rw [←realLineIso_measurePreserving.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    realLineIso_ball x hr,Real.volume_Ioo]
  congr 1
  ring
end
end R324
