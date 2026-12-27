import Caloric.ActualJWConformalHarmonic
import Mathlib.Analysis.Complex.Norm

/-! Exact Euclidean circles and disks under complex inversion away
from zero. The analytic PWB chart comparison later uses actual
mapped closed balls/spheres, not an assumption of invariance.
Source-only. -/
noncomputable section
open scoped Topology ComplexConjugate
namespace Caloric.Actual
open Set Filter Metric Complex Real
set_option maxHeartbeats 1300000

def jwInvBallDen (c:ℂ)(r:ℝ):ℝ:=Complex.normSq c-r^2
def jwInvBallCenter (c:ℂ)(r:ℝ):ℂ:=
  ⟨c.re/jwInvBallDen c r,-c.im/jwInvBallDen c r⟩
def jwInvBallRadius (c:ℂ)(r:ℝ):ℝ:=r/jwInvBallDen c r

theorem jwInvBallDen_pos {c:ℂ}{r:ℝ}(hr:0<r)(hc:r<‖c‖):
    0<jwInvBallDen c r:=by
  rw [jwInvBallDen,Complex.normSq_eq_norm_sq]
  exact sub_pos.mpr ((sq_lt_sq₀ hr.le (norm_nonneg _)).2 hc)

theorem jwInvBallRadius_pos {c:ℂ}{r:ℝ}(hr:0<r)(hc:r<‖c‖):
    0<jwInvBallRadius c r:=div_pos hr (jwInvBallDen_pos hr hc)

/-- Polynomial identity after the actual inverse coordinates. -/
theorem jwInvBall_squared_identity {c w:ℂ}{r:ℝ}(hw:w≠0)(hr:0<r)(hc:r<‖c‖):
    Complex.normSq w * (Complex.normSq (w⁻¹-c)-r^2)=
      jwInvBallDen c r*(Complex.normSq (w-jwInvBallCenter c r)-(jwInvBallRadius c r)^2):=by
  let a:=Complex.normSq w
  let d:=jwInvBallDen c r
  have ha:0<a:=Complex.normSq_pos.mpr hw
  have hd:0<d:=jwInvBallDen_pos hr hc
  have haEq:a=w.re*w.re+w.im*w.im:=Complex.normSq_apply w
  have hdEq:d=c.re*c.re+c.im*c.im-r^2:=by
    change Complex.normSq c-r^2=_
    rw [Complex.normSq_apply]
  change a*(Complex.normSq (w⁻¹-c)-r^2)=
    d*(Complex.normSq (w-⟨c.re/d,-c.im/d⟩)-(r/d)^2)
  rw [Complex.normSq_apply (w⁻¹-c),Complex.normSq_apply (w-⟨c.re/d,-c.im/d⟩)]
  simp only [Complex.sub_re,Complex.sub_im,Complex.inv_re,Complex.inv_im]
  change a*((w.re/a-c.re)*(w.re/a-c.re)+(-w.im/a-c.im)*(-w.im/a-c.im)-r^2)=
    d*((w.re-c.re/d)*(w.re-c.re/d)+(w.im-(-c.im/d))*(w.im-(-c.im/d))-(r/d)^2)
  -- Normal form in which a,d are the indicated positive sums.
  calc
    _= (w.re*w.re+w.im*w.im)/a - 2*(w.re*c.re-w.im*c.im)+a*(c.re*c.re+c.im*c.im-r^2):=by
      field_simp [ha.ne'] <;> ring
    _=1-2*(w.re*c.re-w.im*c.im)+a*d:=by rw [←haEq,←hdEq,div_self ha.ne']
    _= (c.re*c.re+c.im*c.im-r^2)/d - 2*(w.re*c.re-w.im*c.im)+d*(w.re*w.re+w.im*w.im):=by
      rw [←hdEq,←haEq,div_self hd.ne']
      ring
    _=_:=by field_simp [hd.ne'] <;> ring

theorem jwInvBall_mem_ball_iff {c w:ℂ}{r:ℝ}(hw:w≠0)(hr:0<r)(hc:r<‖c‖):
    w⁻¹∈ball c r↔w∈ball (jwInvBallCenter c r) (jwInvBallRadius c r):=by
  have ha:=Complex.normSq_pos.mpr hw
  have hd:=jwInvBallDen_pos hr hc
  have hId:=jwInvBall_squared_identity hw hr hc
  rw [mem_ball,mem_ball,dist_eq_norm,dist_eq_norm,
    ←sq_lt_sq₀ (norm_nonneg _) hr.le,
    ←sq_lt_sq₀ (norm_nonneg _) (jwInvBallRadius_pos hr hc).le,
    ←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  constructor <;> intro h
  · have hNeg:Complex.normSq w*(Complex.normSq (w⁻¹-c)-r^2)<0:=
      mul_neg_of_pos_of_neg ha (sub_neg.mpr h)
    rw [hId] at hNeg
    exact sub_neg.mp (neg_of_mul_neg_right hNeg hd.le)
  · have hNeg:jwInvBallDen c r*(Complex.normSq (w-jwInvBallCenter c r)-(jwInvBallRadius c r)^2)<0:=
      mul_neg_of_pos_of_neg hd (sub_neg.mpr h)
    rw [←hId] at hNeg
    exact sub_neg.mp (neg_of_mul_neg_right hNeg ha.le)

theorem jwInvBall_mem_closedBall_iff {c w:ℂ}{r:ℝ}(hw:w≠0)(hr:0<r)(hc:r<‖c‖):
    w⁻¹∈closedBall c r↔w∈closedBall (jwInvBallCenter c r) (jwInvBallRadius c r):=by
  have ha:=Complex.normSq_pos.mpr hw
  have hd:=jwInvBallDen_pos hr hc
  have hId:=jwInvBall_squared_identity hw hr hc
  rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm,
    ←sq_le_sq₀ (norm_nonneg _) hr.le,
    ←sq_le_sq₀ (norm_nonneg _) (jwInvBallRadius_pos hr hc).le,
    ←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  constructor <;> intro h
  · have hNeg:Complex.normSq w*(Complex.normSq (w⁻¹-c)-r^2)≤0:=
      mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr h)
    rw [hId] at hNeg
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hNeg hd)
  · have hNeg:jwInvBallDen c r*(Complex.normSq (w-jwInvBallCenter c r)-(jwInvBallRadius c r)^2)≤0:=
      mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h)
    rw [←hId] at hNeg
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hNeg ha)

theorem jwInvBall_mem_sphere_iff {c w:ℂ}{r:ℝ}(hw:w≠0)(hr:0<r)(hc:r<‖c‖):
    w⁻¹∈sphere c r↔w∈sphere (jwInvBallCenter c r) (jwInvBallRadius c r):=by
  rw [←closedBall_sdiff_ball,←closedBall_sdiff_ball,Set.mem_sdiff,Set.mem_sdiff,
    jwInvBall_mem_closedBall_iff hw hr hc,jwInvBall_mem_ball_iff hw hr hc]

theorem jwInvBall_center_norm {c:ℂ}{r:ℝ}(hr:0<r)(hc:r<‖c‖):
    ‖jwInvBallCenter c r‖=‖c‖/jwInvBallDen c r:=by
  have hd:=jwInvBallDen_pos hr hc
  have hEq:jwInvBallCenter c r=conj c/(jwInvBallDen c r:ℂ):=by
    apply Complex.ext <;> simp [jwInvBallCenter,Complex.div_ofReal_re,Complex.div_ofReal_im]
  rw [hEq,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]

theorem jwInvBall_avoids_zero {c:ℂ}{r:ℝ}(hr:0<r)(hc:r<‖c‖):
    0∉closedBall (jwInvBallCenter c r) (jwInvBallRadius c r):=by
  intro h
  rw [mem_closedBall,dist_zero_left,jwInvBall_center_norm hr hc,jwInvBallRadius] at h
  exact hc.not_ge ((div_le_div_iff_of_pos_right (jwInvBallDen_pos hr hc)).1 h)

end Caloric.Actual
