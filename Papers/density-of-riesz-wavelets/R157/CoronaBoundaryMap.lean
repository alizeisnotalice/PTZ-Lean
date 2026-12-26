import R157.CoronaTrueSkew
import R157.CoronaPolarStokes
import R157.CoronaWeightedReal
import Mathlib.Analysis.Fourier.AddCircle
namespace R157
open Real
open Set Filter Metric Complex MeasureTheory
open scoped Topology ComplexConjugate ENNReal
noncomputable section
set_option maxHeartbeats 250000
local instance coronaBoundaryPeriodPos:Fact (0<2*Real.pi):=⟨by positivity⟩

def coronaCirclePoint (t:CoronaCircle):ℂ:=fourier 1 t
lemma coronaCirclePoint_norm (t:CoronaCircle):‖coronaCirclePoint t‖=1:=
  Circle.norm_coe _
lemma coronaCirclePoint_mem (t:CoronaCircle):coronaCirclePoint t∈closedBall (0:ℂ) 1:=
  mem_closedBall_zero_iff.mpr (le_of_eq (coronaCirclePoint_norm t))
lemma coronaCirclePoint_continuous:Continuous coronaCirclePoint:=
  (fourier (T:=2*Real.pi) 1).continuous
lemma coronaCirclePoint_real (θ:ℝ):coronaCirclePoint (θ:CoronaCircle)=coronaUnitCircle θ:=by
  rw [coronaCirclePoint,fourier_coe_apply,coronaUnitCircle]
  congr 1
  push_cast
  have hp:((Real.pi:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
lemma coronaFourier_nat_power (n:ℕ)(t:CoronaCircle):
    fourier (n:ℤ) t=(coronaCirclePoint t)^n:=by
  induction n with
  |zero=>simp
  |succ n ih=>
    rw [Nat.cast_succ,fourier_add,ih,pow_succ]
    rfl

/-- Actual bounded boundary data from a continuous disk function with
explicit uniform bound. All classes are true normalized Haar L². -/
def coronaAnalyticBoundary {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall 0 1))
    (C:ℝ)(hC:0≤C)(hB:∀z∈closedBall (0:ℂ) 1,‖F z‖≤C):CoronaBoundedBoundary where
  val:=F∘coronaCirclePoint
  measurable:=(hF.comp_continuous coronaCirclePoint_continuous coronaCirclePoint_mem).aestronglyMeasurable
  C:=C
  hC:=hC
  bound:=Eventually.of_forall (fun t=>hB _ (coronaCirclePoint_mem t))

/-- Actual normalized Fourier coefficient in the geometric polar
boundary average. This is the precise -k-1 orientation needed for
the disk Stokes correction, with period 2π and normalizing factor 1/2π. -/
theorem corona_boundary_negative_coefficient (F:ℂ→ℂ)(k:ℕ):
    fourierCoeff (F∘coronaCirclePoint) (coronaNegativeIndex k)=
      coronaBoundaryPolarMean (fun z=>F z*z^k) 1:=by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  unfold coronaBoundaryPolarMean coronaAngularMean coronaPolarBoundaryFactor coronaPolarF
  simp only [zero_add,one_div]
  apply congrArg (fun w:ℂ=>((2*Real.pi)⁻¹:ℝ)•w)
  apply intervalIntegral.integral_congr
  intro θ hθ
  change fourier (-(coronaNegativeIndex k)) (θ:CoronaCircle) • F (coronaCirclePoint (θ:CoronaCircle))=coronaUnitCircle θ*(F ((1:ℂ)*coronaUnitCircle θ)*((1:ℂ)*coronaUnitCircle θ)^k)
  rw [show -(coronaNegativeIndex k)=((k+1:ℕ):ℤ) by simp [coronaNegativeIndex_apply] <;> ring,
    coronaFourier_nat_power,coronaCirclePoint_real,pow_succ]
  simp only [one_mul,smul_eq_mul]
  ring

lemma coronaAnalyticComplex_contDiffOn {R:ℝ}{F:ℂ→ℂ}(hF:AnalyticOnNhd ℂ F (ball 0 R)):
    ContDiffOn ℝ 1 F (ball 0 R):=
  (show AnalyticOnNhd ℝ F (ball 0 R) from hF.restrictScalars).contDiffOn_of_completeSpace

/-- The true boundary test formula for multiplication of a smooth (not
necessarily analytic) scalar F by z^k. The actual Stokes theorem
kills the antiholomorphic derivative of the monomial. -/
theorem corona_boundary_stokes_moment {R:ℝ}(hR:1<R){F:ℂ→ℂ}
    (hF:ContDiffOn ℝ 1 F (ball 0 R))(k:ℕ):
    fourierCoeff (F∘coronaCirclePoint) (coronaNegativeIndex k)=
      coronaDiskIntegral (fun z=>wirtingerBar F z*z^k):=by
  rw [corona_boundary_negative_coefficient]
  have hPoly:AnalyticOnNhd ℂ (fun z:ℂ=>z^k) (ball 0 R):=analyticOnNhd_id.pow k
  have hCont:ContDiffOn ℝ 1 (fun z=>F z*z^k) (ball 0 R):=
    hF.mul (coronaAnalyticComplex_contDiffOn hPoly)
  rw [actual_corona_disk_stokes hR hCont]
  unfold coronaDiskIntegral
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] at hr
  change (2*r:ℝ)•circleAverage (wirtingerBar (fun z=>F z*z^k)) 0 r=(2*r:ℝ)•circleAverage (fun z=>wirtingerBar F z*z^k) 0 r
  apply congrArg (fun v:ℂ=>(2*r:ℝ)•v)
  apply circleAverage_congr_sphere
  intro z hz
  have hz1:‖z‖≤1:=mem_closedBall_zero_iff.mp (coronaSphere_sub_disk hr hz)
  have hzR:z∈ball (0:ℂ) R:=by rw [Metric.mem_ball,dist_zero_right];exact hz1.trans_lt hR
  have hDF:DifferentiableAt ℝ F z:=
    (hF.contDiffAt (isOpen_ball.mem_nhds hzR)).differentiableAt (by norm_num)
  have hDP:DifferentiableAt ℂ (fun z:ℂ=>z^k) z:=(hPoly z hzR).differentiableAt
  rw [wirtingerBar_mul hDF (hDP.restrictScalars ℝ),holomorphic_wirtingerBar hDP,mul_zero,add_zero]
end
end R157
