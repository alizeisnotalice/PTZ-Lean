import Caloric.ActualJWContourFamilyGeometry
/-! Uniform outer contour ball remains in the unit disk, even
without additional bounds on the arbitrary ancestor side. In
the boundary branch the actual physical disk lies in the
half-unit ball, so the center norm plus radius is at most 1/2.
In the nonboundary branch the exact chosen L=m/(16MS)≤1/16
using genuine probability. This supplies the original log2
constant in the later Green/Stokes argument. Source-only. -/
noncomputable section
open scoped Classical
namespace Caloric.Actual
open Set Metric Complex

theorem closedBall_norm_add_radius_le
    {c:ℂ}{r R:ℝ}(hr:0<r)(hSub:closedBall c r⊆closedBall (0:ℂ) R):
    ‖c‖+r≤R:=by
  by_cases hc:c=0
  · subst c
    have hx:((r:ℝ):ℂ)∈closedBall (0:ℂ) r:=by
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    have h:=hSub hx
    simpa [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using h
  · have hn:0<‖c‖:=norm_pos_iff.mpr hc
    let q:ℝ:=r/‖c‖
    have hq:0<q:=div_pos hr hn
    let z:ℂ:=(1+q)•c
    have hz:z∈closedBall c r:=by
      rw [mem_closedBall,dist_eq_norm]
      have e:z-c=q•c:=by unfold z;rw [add_smul,one_smul];abel
      rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos hq]
      unfold q
      rw [div_mul_cancel₀ _ hn.ne']
    have hzN:‖z‖=‖c‖+r:=by
      unfold z
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith:0<1+q),add_mul,one_mul]
      unfold q
      rw [div_mul_cancel₀ _ hn.ne']
    have h:=hSub hz
    rw [mem_closedBall,dist_zero_right,hzN] at h
    exact h

theorem jw_boundary_outer_unit {c:ℂ}{r R:ℝ}(hr:0<r)
    (hSub:closedBall c r⊆closedBall (0:ℂ) (1/2:ℝ))(hR:R≤5*r/4):
    ball c R⊆ball (0:ℂ) 1:=by
  have h:=closedBall_norm_add_radius_le hr hSub
  intro z hz
  have hzN:‖z-c‖<R:=by simpa [dist_eq_norm] using mem_ball.mp hz
  have hT:=norm_add_le (z-c) c
  rw [sub_add_cancel] at hT
  rw [mem_ball,dist_zero_right]
  linarith [norm_nonneg c]

theorem jw_nonboundary_outer_unit {c:ℂ}{m M:ℝ}
    (hm:0<m)(hm1:m≤1)(hM:1≤M)(N:ℕ)(hN:0<N)
    (hc:‖c‖≤1/2):
    ball c (Real.exp 4*(m/(jwContourConstant*M*(N:ℝ))))⊆ball (0:ℂ) 1:=by
  have hMpos:0<M:=by linarith
  have hNp:0<(N:ℝ):=by exact_mod_cast hN
  have hN1:1≤(N:ℝ):=by exact_mod_cast hN
  have hR:Real.exp 4*(m/(jwContourConstant*M*(N:ℝ)))=m/(16*M*(N:ℝ)):=by
    unfold jwContourConstant
    field_simp [hMpos.ne',hNp.ne',(Real.exp_pos 4).ne']
    <;> ring
  have hR1:m/(16*M*(N:ℝ))≤1/16:=by
    apply (div_le_iff₀ (by positivity:0<16*M*(N:ℝ))).mpr
    have h:=one_le_mul_of_one_le_of_one_le hM hN1
    nlinarith
  intro z hz
  rw [mem_ball,dist_eq_norm,hR] at hz
  have hT:=norm_add_le (z-c) c
  rw [sub_add_cancel] at hT
  rw [mem_ball,dist_zero_right]
  linarith

#print axioms closedBall_norm_add_radius_le
#print axioms jw_boundary_outer_unit
#print axioms jw_nonboundary_outer_unit
end Caloric.Actual
