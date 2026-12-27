import Caloric.ActualJWHarmonicSplit
/-! The two literal spatial domains in Jones--Wolff's disk
replacement: a common outside domain and one inside disk with
one small obstacle. Their actual first-hit measures are carried
by the specified absorbing obstacle and the opposite circle.
Source-only. -/
noncomputable section
open scoped ENNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Metric MeasureTheory

def jwInsideDomain (K:Set (Spatial 2))(R:ℝ):Set (Spatial 2):=
  ball 0 R \ K

def jwOutsideDomain (G:Set (Spatial 2))(r:ℝ):Set (Spatial 2):=
  (closedBall 0 r ∪ G)ᶜ

def jwGlobalDomain (K G:Set (Spatial 2)):Set (Spatial 2):=(K∪G)ᶜ

theorem jwInsideDomain_open {K:Set (Spatial 2)}(hK:IsClosed K)(R:ℝ):
    IsOpen (jwInsideDomain K R):=isOpen_ball.sdiff hK

theorem jwOutsideDomain_open {G:Set (Spatial 2)}(hG:IsClosed G)(r:ℝ):
    IsOpen (jwOutsideDomain G r):=(isClosed_closedBall.union hG).isOpen_compl

theorem jwGlobalDomain_open {K G:Set (Spatial 2)}(hK:IsClosed K)(hG:IsClosed G):
    IsOpen (jwGlobalDomain K G):=(hK.union hG).isOpen_compl

theorem jwInsideDomain_frontier {K:Set (Spatial 2)}(hK:IsClosed K)(R:ℝ):
    frontier (jwInsideDomain K R)⊆K∪sphere 0 R:=by
  unfold jwInsideDomain
  rw [sdiff_eq]
  intro x hx
  rcases frontier_inter_subset _ _ hx with h|h
  · exact Or.inr (frontier_ball_subset_sphere h.1)
  · rw [frontier_compl] at h
    exact Or.inl (hK.frontier_subset h.2)

theorem jwOutsideDomain_frontier {G:Set (Spatial 2)}(hG:IsClosed G)(r:ℝ):
    frontier (jwOutsideDomain G r)⊆G∪sphere 0 r:=by
  unfold jwOutsideDomain
  rw [frontier_compl]
  intro x hx
  rcases frontier_union_subset _ _ hx with h|h
  · exact Or.inr (frontier_closedBall_subset_sphere h.1)
  · exact Or.inl (hG.frontier_subset h.2)

theorem jwInsideDomain_subset_global {K G:Set (Spatial 2)}{R:ℝ}
    (hG:G⊆(closedBall 0 R)ᶜ):
    jwInsideDomain K R⊆jwGlobalDomain K G:=by
  intro x hx h
  rcases h with hk|hg
  · exact hx.2 hk
  · exact hG hg (ball_subset_closedBall hx.1)

theorem jwOutsideDomain_subset_global {K G:Set (Spatial 2)}{r:ℝ}
    (hK:K⊆ball 0 r):
    jwOutsideDomain G r⊆jwGlobalDomain K G:=by
  intro x hx h
  rcases h with hk|hg
  · exact hx (Or.inl (ball_subset_closedBall (hK hk)))
  · exact hx (Or.inr hg)

theorem jwMidcircle_mem_inside {K:Set (Spatial 2)}{r R:ℝ}
    (hK:K⊆ball 0 r)(hrR:r<R){x:Spatial 2}(hx:x∈sphere 0 r):
    x∈jwInsideDomain K R:=by
  refine ⟨?_ ,?_⟩
  · apply Metric.mem_ball.mpr
    rw [Metric.mem_sphere.mp hx]
    exact hrR
  · intro h
    exact (Metric.mem_ball.mp (hK h)).ne (Metric.mem_sphere.mp hx)

theorem jwOuterCircle_mem_outside {G:Set (Spatial 2)}{r R:ℝ}
    (hG:G⊆(closedBall 0 R)ᶜ)(hrR:r<R)
    {x:Spatial 2}(hx:x∈sphere 0 R):
    x∈jwOutsideDomain G r:=by
  intro h
  rcases h with h|h
  · have hle:=Metric.mem_closedBall.mp h
    rw [Metric.mem_sphere.mp hx] at hle
    exact hrR.not_ge hle
  · exact hG h (Metric.mem_closedBall.mpr (Metric.mem_sphere.mp hx).le)

theorem jwInner_exit_split {K G E:Set (Spatial 2)}
    (hK:IsClosed K)(hG:IsClosed G)(hE:MeasurableSet E)
    {r R:ℝ}(hKsmall:K⊆ball 0 r)(hGfar:G⊆(closedBall 0 R)ᶜ)
    (hrR:r<R){x:Spatial 2}(hx:x∈sphere 0 r):
    jwHitProb (jwGlobalDomain K G) E x=
      jwHitProb (jwInsideDomain K R) (E∩K) x+
      ∫y in sphere 0 R,jwHitProb (jwGlobalDomain K G) E y
        ∂harmonicMeasure (jwInsideDomain K R) x:=by
  have hD:=jwInsideDomain_open hK R
  have hDc:(jwInsideDomain K R)ᶜ.Nonempty:=by
    obtain ⟨w,hw⟩:=exists_norm_eq (Spatial 2) (c:=max R 0) (le_max_right _ _)
    refine ⟨w,?_⟩
    intro hh
    exact (not_lt_of_ge (le_max_left R 0)) (by simpa [mem_ball,dist_zero_right,hw] using hh.1)
  have hDisj:Disjoint K (sphere (0:Spatial 2) R):=by
    apply Set.disjoint_left.mpr
    intro z hz hs
    have ht:=Metric.mem_ball.mp (hKsmall hz)
    rw [Metric.mem_sphere.mp hs] at ht
    linarith
  apply jwHitProb_nested_two_piece hD hDc (jwGlobalDomain_open hK hG)
    (jwInsideDomain_subset_global hGfar) x hE hK.measurableSet
    isClosed_sphere.measurableSet hDisj (fun z h=>by simpa [jwGlobalDomain] using (show z∈K∪G from Or.inl h))
  exact measure_mono_null (compl_subset_compl.mpr (jwInsideDomain_frontier hK R))
    (harmonicMeasure_frontier_full hD (jwMidcircle_mem_inside hKsmall hrR hx))

theorem jwOuter_exit_split {K G E:Set (Spatial 2)}
    (hK:IsClosed K)(hG:IsClosed G)(hE:MeasurableSet E)
    {r R:ℝ}(hr:0<r)(hKsmall:K⊆ball 0 r)(hGfar:G⊆(closedBall 0 R)ᶜ)
    (hrR:r<R){y:Spatial 2}(hy:y∈jwOutsideDomain G r):
    jwHitProb (jwGlobalDomain K G) E y=
      jwHitProb (jwOutsideDomain G r) (E∩G) y+
      ∫x in sphere 0 r,jwHitProb (jwGlobalDomain K G) E x
        ∂harmonicMeasure (jwOutsideDomain G r) y:=by
  have hD:=jwOutsideDomain_open hG r
  have hDc:(jwOutsideDomain G r)ᶜ.Nonempty:=by
    exact ⟨0,by simp [jwOutsideDomain,hr.le]⟩
  have hDisj:Disjoint G (sphere (0:Spatial 2) r):=by
    apply Set.disjoint_left.mpr
    intro z hz hs
    exact hGfar hz (Metric.mem_closedBall.mpr ((Metric.mem_sphere.mp hs).trans_le hrR.le))
  apply jwHitProb_nested_two_piece hD hDc (jwGlobalDomain_open hK hG)
    (jwOutsideDomain_subset_global hKsmall) y hE hG.measurableSet
    isClosed_sphere.measurableSet hDisj (fun z h=>by simpa [jwGlobalDomain] using (show z∈K∪G from Or.inr h))
  exact measure_mono_null (compl_subset_compl.mpr (jwOutsideDomain_frontier hG r))
    (harmonicMeasure_frontier_full hD hy)

#print axioms jwInsideDomain_frontier
#print axioms jwOutsideDomain_frontier
#print axioms jwInner_exit_split
#print axioms jwOuter_exit_split
end Caloric.Actual
