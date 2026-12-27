import Caloric.ActualJWStokesCutoff

/-! Finite-hole planar Stokes, with all actual geometric hypotheses.
The smooth extension matches the real form on a neighborhood of
the safe compact set. True disk Stokes and the actual measurable
disjoint-union identity supply the global transport. Tangent
closures of holes are permitted; only open disks are required
pairwise disjoint. No abstract homology premise. Source-only. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal NNReal Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real Complex
set_option maxHeartbeats 3000000

def jwCircleHoles {ι:Type*}(c:ι→ℂ)(r:ι→ℝ):Set ℂ:=⋃i,ball (c i) (r i)

def jwCircleSafe {ι:Type*}(c₀:ℂ)(R:ℝ)(c:ι→ℂ)(r:ι→ℝ):Set ℂ:=
  closedBall c₀ R\jwCircleHoles c r

theorem jwCircleHoles_open {ι:Type*}(c:ι→ℂ)(r:ι→ℝ):IsOpen (jwCircleHoles c r):=
  isOpen_iUnion fun _=>isOpen_ball

theorem jwCircleSafe_compact {ι:Type*}(c₀:ℂ)(R:ℝ)(c:ι→ℂ)(r:ι→ℝ):
    IsCompact (jwCircleSafe c₀ R c r):=
  (isCompact_closedBall c₀ R).diff (jwCircleHoles_open c r)

theorem jwCircleSafe_outer {ι:Type*}{c₀:ℂ}{R:ℝ}{c:ι→ℂ}{r:ι→ℝ}
    (hContain:∀i,closedBall (c i) (r i)⊆ball c₀ R):
    sphere c₀ R⊆jwCircleSafe c₀ R c r:=by
  intro z hz
  refine ⟨sphere_subset_closedBall hz,?_⟩
  intro hIn
  obtain ⟨i,hi⟩:=mem_iUnion.mp hIn
  exact (not_lt_of_ge (mem_sphere.mp hz).ge)
    (mem_ball.mp (hContain i (ball_subset_closedBall hi)))

theorem jwCircleSafe_inner {ι:Type*}{c₀:ℂ}{R:ℝ}{c:ι→ℂ}{r:ι→ℝ}
    (hr:∀i,0<r i)(hContain:∀i,closedBall (c i) (r i)⊆ball c₀ R)
    (hDisj:Pairwise (fun i j=>Disjoint (ball (c i) (r i)) (ball (c j) (r j))))(i:ι):
    sphere (c i) (r i)⊆jwCircleSafe c₀ R c r:=by
  intro z hz
  refine ⟨ball_subset_closedBall (hContain i (sphere_subset_closedBall hz)),?_⟩
  intro hIn
  obtain ⟨j,hj⟩:=mem_iUnion.mp hIn
  by_cases hij:i=j
  · subst j
    exact (not_lt_of_ge (mem_sphere.mp hz).ge) (mem_ball.mp hj)
  · have hd:Disjoint (closure (ball (c i) (r i))) (ball (c j) (r j)):=
      (hDisj hij).closure_left isOpen_ball
    have hi:z∈closure (ball (c i) (r i)):=by
      rw [closure_ball _ (hr i).ne']
      exact sphere_subset_closedBall hz
    exact Set.disjoint_left.mp hd hi hj

/-- Full finite-circle planar Stokes. Every hole is strictly inside
the outer circle, the open holes are pairwise disjoint, and the
real form is genuinely C¹ in an open neighborhood of the compact
safe set with symmetric derivative there. -/
theorem jw_finite_circle_stokes {ι:Type*}[Fintype ι]
    (c₀:ℂ){R:ℝ}(hR:0<R)(c:ι→ℂ)(r:ι→ℝ)
    (hr:∀i,0<r i)(hContain:∀i,closedBall (c i) (r i)⊆ball c₀ R)
    (hDisj:Pairwise (fun i j=>Disjoint (ball (c i) (r i)) (ball (c j) (r j))))
    (ω:JWRealOneForm){U:Set ℂ}(hU:IsOpen U)
    (hSafe:jwCircleSafe c₀ R c r⊆U)
    (hω:ContDiffOn ℝ 1 ω U)
    (hClosed:∀z∈jwCircleSafe c₀ R c r,∀v w:ℂ,fderiv ℝ ω z v w=fderiv ℝ ω z w v):
    jwCircleFormIntegral ω c₀ R=∑i,jwCircleFormIntegral ω (c i) (r i):=by
  let K:=jwCircleSafe c₀ R c r
  let H:=jwCircleHoles c r
  obtain ⟨ν,hν,hEq,hCurl⟩:=jw_form_extension_closed (jwCircleSafe_compact c₀ R c r)
    hU hSafe ω hω hClosed
  let g:=jwFormCurl ν
  have hC:Continuous g:=jwFormCurl_continuous hν
  have hI:IntegrableOn g (ball c₀ R):=
    (hC.continuousOn.integrableOn_compact (isCompact_closedBall c₀ R)).mono_set ball_subset_closedBall
  have hInt:∀i,IntegrableOn g (ball (c i) (r i)):=fun i=>
    hI.mono_set (ball_subset_closedBall.trans (hContain i))
  have hHm:MeasurableSet H:=(jwCircleHoles_open c r).measurableSet
  have hHsub:H⊆ball c₀ R:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    exact hContain i (ball_subset_closedBall hi)
  have hPart:=integral_inter_add_sdiff (μ:=volume) hHm hI
  have hInter:ball c₀ R∩H=H:=inter_eq_right.mpr hHsub
  have hZero:∫z in ball c₀ R\H,g z=0:=by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    exact hCurl z ⟨ball_subset_closedBall hz.1,hz.2⟩
  rw [hInter,hZero,add_zero] at hPart
  have hSum:∫z in H,g z=∑i,∫z in ball (c i) (r i),g z:=
    integral_iUnion_fintype (fun _=>isOpen_ball.measurableSet) hDisj hInt
  calc
    jwCircleFormIntegral ω c₀ R=jwCircleFormIntegral ν c₀ R:=
      jwCircleFormIntegral_congr hR.le (fun z hz=>(hEq (jwCircleSafe_outer hContain hz)).symm)
    _=∫z in ball c₀ R,g z:=jw_disk_stokes ν hν c₀ hR
    _=∫z in H,g z:=hPart.symm
    _=∑i,∫z in ball (c i) (r i),g z:=hSum
    _=∑i,jwCircleFormIntegral ω (c i) (r i):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [←jw_disk_stokes ν hν (c i) (hr i)]
      exact jwCircleFormIntegral_congr (hr i).le
        (fun z hz=>hEq (jwCircleSafe_inner hr hContain hDisj i hz))

/-- Literal positively oriented angle integrals on [0,2π], the
normalization used in the critical/tangent flux calculation. -/
theorem jw_finite_circle_stokes_posangle {ι:Type*}[Fintype ι]
    (c₀:ℂ){R:ℝ}(hR:0<R)(c:ι→ℂ)(r:ι→ℝ)
    (hr:∀i,0<r i)(hContain:∀i,closedBall (c i) (r i)⊆ball c₀ R)
    (hDisj:Pairwise (fun i j=>Disjoint (ball (c i) (r i)) (ball (c j) (r j))))
    (ω:JWRealOneForm){U:Set ℂ}(hU:IsOpen U)
    (hSafe:jwCircleSafe c₀ R c r⊆U)
    (hω:ContDiffOn ℝ 1 ω U)
    (hClosed:∀z∈jwCircleSafe c₀ R c r,∀v w:ℂ,fderiv ℝ ω z v w=fderiv ℝ ω z w v):
    (∫θ in (0:ℝ)..(2*Real.pi),ω (circleMap c₀ R θ) (circleMap 0 R θ*I))=
      ∑i,∫θ in (0:ℝ)..(2*Real.pi),ω (circleMap (c i) (r i) θ) (circleMap 0 (r i) θ*I):=by
  simpa only [jwCircleFormIntegral_posangle] using
    jw_finite_circle_stokes c₀ hR c r hr hContain hDisj ω hU hSafe hω hClosed

#print axioms jwCircleSafe_inner
#print axioms jw_finite_circle_stokes
#print axioms jw_finite_circle_stokes_posangle
end Caloric.Actual
