import R136.BVSmoothedCompact
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Uniform approximation at a fixed mollification scale by finitely many
members of the same smoothed family on the inner closed ball. -/
theorem molllification_finite_net {d:ℕ} (us:ℕ→BVSpace d→ℝ)
    (hu:∀ j,LocallyIntegrable (us j) volume) (c:BVSpace d) (n:ℕ) {r s M:ℝ}
    (hs:r+(shrinkingBump d n).rOut< s) (hM:0 ≤ M)
    (hBound:∀ j,(∫ y in ball c s,‖us j y‖) ≤ M) {ε:ℝ} (hε:0<ε):
    ∃ J:Set ℕ,J.Finite ∧ ∀ j,∃ k∈J,∀ x∈closedBall c r,‖mollification (us j) n x-mollification (us k) n x‖  ≤  ε:=by
  obtain ⟨K,L,hK,hL,hKB,hLB⟩:=local_mollification_uniform_bounds us hu c n hs hM hBound
  let B:=closedBall c r
  letI:CompactSpace B:=(isCompact_iff_compactSpace.mp (isCompact_closedBall c r))
  let F:ℕ→(BoundedContinuousFunction B ℝ):=fun j=>BoundedContinuousFunction.mkOfCompact
    ⟨(fun x:B=>mollification (us j) n x),((mollification_contDiff (hu j) n).continuous.comp continuous_subtype_val)⟩
  have hVal(j:ℕ) (x:B):F j x=mollification (us j) n x:=rfl
  have hValBound(f:BoundedContinuousFunction B ℝ) (x:B) (hf:f∈range F):f x∈Icc (-K) K:=by
    obtain ⟨j,rfl⟩:=hf
    rw [hVal]
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hKB j x x.property)
  have hEqui:Equicontinuous (fun f:range F=>fun x:B=>f.val x):=by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro δ hδ
    refine ⟨δ/(L+1),by positivity,?_⟩
    intro y hy f
    obtain ⟨j,hj⟩:=f.property
    have H:dist (F j x) (F j y)  ≤  L*dist x y:=by
      rw [hVal,hVal,Real.dist_eq,←Real.norm_eq_abs]
      exact hLB j x y x.property y.property
    change dist (f.val x) (f.val y)< δ
    rw [←hj]
    refine H.trans_lt ?_
    rw [dist_comm] at hy
    have HH:dist x y*(L+1)< δ:=(lt_div_iff₀ (by positivity:L+1>0)).mp hy
    nlinarith [dist_nonneg (x:=x) (y:=y)]
  have hC:=BoundedContinuousFunction.arzela_ascoli (Icc (-K) K) isCompact_Icc (range F) hValBound hEqui
  have hTot:TotallyBounded (range F):=hC.totallyBounded.subset subset_closure
  obtain ⟨T,hT,hTf,hCover⟩:=Metric.finite_approx_of_totallyBounded hTot ε hε
  choose pick hpick using fun t:T=>hT t.property
  let J:=range pick
  letI:Finite T:=hTf.to_subtype
  have hJ:J.Finite:=Set.finite_range pick
  refine ⟨J,hJ,?_⟩
  intro j
  obtain ⟨g,hg,hjg⟩:=mem_iUnion₂.mp (hCover (mem_range_self j))
  let k:=pick ⟨g,hg⟩
  refine ⟨k,mem_range_self (f:=pick) (⟨g,hg⟩:T),?_⟩
  intro x hx
  have H:dist (F j) (F k)< ε:=by rw [hpick ⟨g,hg⟩];exact hjg
  have H':dist (F j ⟨x,hx⟩) (F k ⟨x,hx⟩) ≤ dist (F j) (F k):=
    BoundedContinuousFunction.dist_coe_le_dist (f:=F j) (g:=F k) (⟨x,hx⟩:B)
  exact (by simpa [hVal,Real.dist_eq,Real.norm_eq_abs] using H'.trans H.le)

end
end R136
