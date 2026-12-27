import Caloric.ActualJWInversionBalls
import Caloric.ActualPlanarComplexTransport

/-! Pointwise inversion respects the real harmonic comparison
property in the precise PWB definition on punctured planar charts.
This is a local chart covariance; no claim is made about removable
singularities at the excluded pole or about equilibrium measures.
Source-only. -/
noncomputable section
namespace Caloric.Actual
open Set Filter Metric Complex InnerProductSpace
open scoped Topology

def jwFiniteBallComparison (D : Set ℂ) (v:ℂ→EReal) : Prop :=
  ∀c:ℂ,∀r>0,closedBall c r⊆D→∀h:ℂ→ℝ,
    ContinuousOn h (closedBall c r)→HarmonicOnNhd h (ball c r)→
    (∀y∈sphere c r,(h y:EReal)≤v y)→∀y∈ball c r,(h y:EReal)≤v y

def jwPuncturedInverse (D:Set ℂ):Set ℂ:={z|z≠0∧z⁻¹∈D}

theorem jw_inverse_ball_comparison {D:Set ℂ}{v:ℂ→EReal}
    (hV:jwFiniteBallComparison D v):
    jwFiniteBallComparison (jwPuncturedInverse D) (v∘Inv.inv):=by
  intro c r hr hSub h hh hH hB y hy
  have hZero: (0:ℂ)∉closedBall c r:=fun hz=>(hSub hz).1 rfl
  have hc:r<‖c‖:=by
    apply lt_of_not_ge
    intro hge
    apply hZero
    rwa [mem_closedBall,dist_zero_left]
  let c':=jwInvBallCenter c r
  let r':=jwInvBallRadius c r
  have hr':0<r':=jwInvBallRadius_pos hr hc
  have hNz:∀w∈closedBall c' r',w≠0:=by
    intro w hw eq
    exact jwInvBall_avoids_zero hr hc (eq ▸ hw)
  have hMap:MapsTo Inv.inv (closedBall c' r') (closedBall c r):=
    fun w hw=>(jwInvBall_mem_closedBall_iff (hNz w hw) hr hc).mpr hw
  have hSub':closedBall c' r'⊆D:=by
    intro w hw
    have hQ:=hSub (hMap hw)
    simpa only [jwPuncturedInverse,mem_setOf_eq,inv_inv] using hQ.2
  have hC:ContinuousOn (Inv.inv:ℂ→ℂ) (closedBall c' r'):=
    fun w hw=>(continuousAt_inv₀ (hNz w hw)).continuousWithinAt
  have hH':HarmonicOnNhd (h∘Inv.inv) (ball c' r'):=by
    intro w hw
    have hw0:=hNz w (ball_subset_closedBall hw)
    exact jw_harmonicAt_comp_analytic
      (hH _ ((jwInvBall_mem_ball_iff hw0 hr hc).mpr hw)) (analyticAt_inv hw0)
  have hB':∀w∈sphere c' r',((h∘Inv.inv) w:EReal)≤v w:=by
    intro w hw
    have hw0:=hNz w (sphere_subset_closedBall hw)
    have H:=hB _ ((jwInvBall_mem_sphere_iff hw0 hr hc).mpr hw)
    simpa only [Function.comp_apply,inv_inv] using H
  have hy0: y≠0:=(hSub (ball_subset_closedBall hy)).1
  have hy':y⁻¹∈ball c' r':=(jwInvBall_mem_ball_iff (inv_ne_zero hy0) hr hc).mp
    (by simpa only [inv_inv] using hy)
  have H:=hV c' r' hr' hSub' (h∘Inv.inv) (hh.comp hC hMap) hH' hB' _ hy'
  simpa only [Function.comp_apply,inv_inv] using H

theorem jw_inverse_ball_comparison_iff {D:Set ℂ}{v:ℂ→EReal}(h0:0∉D):
    jwFiniteBallComparison D v↔jwFiniteBallComparison (jwPuncturedInverse D) (v∘Inv.inv):=by
  refine ⟨jw_inverse_ball_comparison,?_⟩
  intro h
  have H:=jw_inverse_ball_comparison h
  have hSet:jwPuncturedInverse (jwPuncturedInverse D)=D:=by
    ext w
    simp only [jwPuncturedInverse,mem_setOf_eq,inv_inv,inv_eq_zero]
    constructor
    · exact fun h=>h.2.2
    · intro hw
      have hw0:w≠0:=fun eq=>h0 (eq ▸ hw)
      exact ⟨hw0,inv_ne_zero hw0,hw⟩
  have hFun:(v∘Inv.inv)∘Inv.inv=v:=by funext w;simp
  rwa [hSet,hFun] at H

theorem jw_inverse_upper_local {D:Set ℂ}{f:ℂ→ℝ}{v:ℂ→EReal}
    (hV:complexUpperClass D f v):
    LowerSemicontinuousOn (v∘Inv.inv) (jwPuncturedInverse D)∧
    jwFiniteBallComparison (jwPuncturedInverse D) (v∘Inv.inv)∧
    (∃L:ℝ,∀y∈jwPuncturedInverse D,(L:EReal)≤(v∘Inv.inv) y):=by
  refine ⟨?_,jw_inverse_ball_comparison hV.2.1,?_⟩
  · exact hV.1.comp (fun y hy=>(continuousAt_inv₀ hy.1).continuousWithinAt) (fun y hy=>hy.2)
  · obtain ⟨L,hL⟩:=hV.2.2.1
    exact ⟨L,fun y hy=>hL _ hy.2⟩

end Caloric.Actual
