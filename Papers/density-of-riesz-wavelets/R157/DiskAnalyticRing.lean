import R157.AnalyticCompactGCD
import R157.AnalyticCompactMatrixInverse
import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.FreeModule.PID
namespace R157
open Set Filter Function Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

abbrev ClosedHardyDisk:=closedBall (0:ℂ) 1

/-- Restrictions of functions analytic on a neighborhood of the closed
disk form the source ring. Equality is literal pointwise equality on
the closed disk; identity of analytic functions on its interior
provides the same algebra as holomorphic germs along it.
No quotient whose elements are inaccessible to evaluation. -/
def diskAnalyticSubring:Subring (ClosedHardyDisk→ℂ) where
  carrier:={u|∃f:ℂ→ℂ,AnalyticOnNhd ℂ f ClosedHardyDisk ∧ ∀z:ClosedHardyDisk,f z=u z}
  zero_mem':=⟨0,analyticOnNhd_const,fun _=>rfl⟩
  one_mem':=⟨1,analyticOnNhd_const,fun _=>rfl⟩
  add_mem':=by
    rintro u v ⟨f,hf,hU⟩ ⟨g,hg,hV⟩
    exact ⟨f+g,hf.add hg,fun z=>by change f z+g z=u z+v z; rw [hU,hV]⟩
  mul_mem':=by
    rintro u v ⟨f,hf,hU⟩ ⟨g,hg,hV⟩
    exact ⟨f*g,hf.mul hg,fun z=>by change f z*g z=u z*v z; rw [hU,hV]⟩
  neg_mem':=by
    rintro u ⟨f,hf,hU⟩
    exact ⟨-f,hf.neg,fun z=>by change -f z= -u z;rw [hU]⟩

abbrev DiskAnalyticRing:=↥diskAnalyticSubring

def diskLift (f:ℂ→ℂ)(hf:AnalyticOnNhd ℂ f ClosedHardyDisk):DiskAnalyticRing:=
  ⟨fun z=>f z,⟨f,hf,fun z=>rfl⟩⟩
def diskEval (z:ClosedHardyDisk):DiskAnalyticRing→+*ℂ where
  toFun u:=u.1 z
  map_zero':=rfl
  map_one':=rfl
  map_add' _ _:=rfl
  map_mul' _ _:=rfl

lemma diskAnalytic_ext {u v:DiskAnalyticRing}
    (h:∀z:ClosedHardyDisk,diskEval z u=diskEval z v):u=v:=by
  apply Subtype.ext
  funext z;exact h z

lemma diskLift_eval (f:ℂ→ℂ)(hf:AnalyticOnNhd ℂ f ClosedHardyDisk)(z:ClosedHardyDisk):
    diskEval z (diskLift f hf)=f z:=rfl
lemma diskLift_eq_zero_iff (f:ℂ→ℂ)(hf:AnalyticOnNhd ℂ f ClosedHardyDisk):
    diskLift f hf=0↔EqOn f 0 ClosedHardyDisk:=by
  constructor
  · intro H z hz
    exact congrArg (diskEval ⟨z,hz⟩) H
  · intro H
    apply diskAnalytic_ext
    intro z;exact H z.property

lemma diskLift_nonzero_interior (f:ℂ→ℂ)(hf:AnalyticOnNhd ℂ f ClosedHardyDisk)
    (hN:diskLift f hf≠0):∃z∈ball (0:ℂ) 1,f z≠0:=by
  by_contra! H
  apply hN
  apply (diskLift_eq_zero_iff f hf).2
  have hE:f=ᶠ[𝓝 0] 0:=by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    exact H z hz
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_closedBall (0:ℂ) 1).isPreconnected (mem_closedBall_self zero_le_one) hE

instance diskAnalytic_nontrivial:Nontrivial DiskAnalyticRing:=by
  refine ⟨⟨0,1,?_⟩⟩
  intro H
  have h:=congrArg (diskEval ⟨0,mem_closedBall_self zero_le_one⟩) H
  exact zero_ne_one h

instance diskAnalytic_noZeroDivisors:NoZeroDivisors DiskAnalyticRing where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y hxy
    by_cases hX:x=0
    · exact Or.inl hX
    · right
      obtain ⟨f,hf,hx⟩:=x.property
      obtain ⟨g,hg,hy⟩:=y.property
      have hxLift:diskLift f hf=x:=diskAnalytic_ext hx
      have hyLift:diskLift g hg=y:=diskAnalytic_ext hy
      obtain ⟨z,hz,hfz⟩:=diskLift_nonzero_interior f hf (by rw [hxLift];exact hX)
      have hNe:∀ᶠ w in 𝓝 z,f w≠0:=
        (hf z (ball_subset_closedBall hz)).continuousAt.eventually_ne hfz
      have hBg:∀ᶠ w in 𝓝 z,w∈ball (0:ℂ) 1:=isOpen_ball.mem_nhds hz
      have hEv:g=ᶠ[𝓝 z] 0:=by
        filter_upwards [hNe,hBg] with w hw hb
        have h:diskEval ⟨w,ball_subset_closedBall hb⟩ (x*y)=0:=
          congrArg (diskEval ⟨w,ball_subset_closedBall hb⟩) hxy
        rw [←hxLift,←hyLift,map_mul,diskLift_eval,diskLift_eval] at h
        exact (mul_eq_zero.mp h).resolve_left hw
      rw [←hyLift]
      apply (diskLift_eq_zero_iff g hg).2
      exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall (0:ℂ) 1).isPreconnected (ball_subset_closedBall hz) hEv

instance diskAnalytic_isDomain:IsDomain DiskAnalyticRing:=NoZeroDivisors.to_isDomain _

lemma diskLift_order_finite (f:ℂ→ℂ)(hf:AnalyticOnNhd ℂ f ClosedHardyDisk)
    (hne:diskLift f hf≠0):∀z∈ClosedHardyDisk,meromorphicOrderAt f z≠⊤:=by
  obtain ⟨a,ha,hfa⟩:=diskLift_nonzero_interior f hf hne
  exact analytic_order_finite_on_connected
    (convex_closedBall (0:ℂ) 1).isPreconnected hf (ball_subset_closedBall ha) hfa

lemma diskAnalytic_isUnit_of_nonzero {x:DiskAnalyticRing}
    (h:∀z:ClosedHardyDisk,diskEval z x≠0):IsUnit x:=by
  obtain ⟨f,hf,hRep⟩:=x.property
  have hN:∀z∈ClosedHardyDisk,f z≠0:=by
    intro z hz
    rw [hRep ⟨z,hz⟩]
    exact h ⟨z,hz⟩
  let q:=diskLift (fun z=>(f z)⁻¹) (hf.inv hN)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨q,?_⟩
  apply diskAnalytic_ext;intro z
  rw [map_mul,map_one,diskLift_eval]
  change x.1 z*(f (z:ℂ))⁻¹=1
  rw [←hRep z]
  exact mul_inv_cancel₀ (hN z z.property)
end
end R157
