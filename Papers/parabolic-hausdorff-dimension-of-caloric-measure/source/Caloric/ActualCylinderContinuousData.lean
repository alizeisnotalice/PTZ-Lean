import Caloric.ActualBallCylinderBoundary
import Caloric.ActualInteriorExitContinuity
import Mathlib.Topology.Sequences

/-! True bounded first-exit function with given continuous ambient data
outside the cylinder. Genuine continuity at all interior and parabolic
boundary points (not top-interior singular points), from the explicit
sequential stochastic results. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1500000

def actualBallCylinderSolution {n:ℕ}(x:Spatial n)(r a b:ℝ)
    (φ:SpaceTime n→ᵇℝ)(z:SpaceTime n):ℝ:=
  if z∈actualBallCylinder x r a b then
    ∫w,φ w∂caloricMeasure (wienerMeasure n) .backward (actualBallCylinder x r a b) z
  else φ z

theorem actualBallCylinderSolution_norm {n:ℕ}(x:Spatial n)(r:ℝ){a b:ℝ}(hab:a<b)
    (φ:SpaceTime n→ᵇℝ)(z:SpaceTime n):
    ‖actualBallCylinderSolution x r a b φ z‖≤‖φ‖:=by
  unfold actualBallCylinderSolution
  split_ifs with h
  · let μ:=caloricMeasure (wienerMeasure n) .backward (actualBallCylinder x r a b) z
    letI:IsProbabilityMeasure μ:=caloricMeasure_probability_of_time_width
      (wienerLaw_actual n) (actualBallCylinder_open x r a b) hab
      (fun w hw=>((actualBallCylinder_mem x r a b w).1 hw).2) .backward h
    have hBound:=norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all μ fun w=>φ.norm_coe_le_norm w)
    simpa [μ,measure_univ] using hBound
  · exact φ.norm_coe_le_norm z

theorem actualBallCylinderSolution_interior_continuous {n:ℕ}(x:Spatial n)(r:ℝ){a b:ℝ}(hab:a<b)
    (φ:SpaceTime n→ᵇℝ)(z:SpaceTime n)(hz:z∈actualBallCylinder x r a b):
    ContinuousAt (actualBallCylinderSolution x r a b φ) z:=by
  let Ω:=actualBallCylinder x r a b
  have hΩ:IsOpen Ω:=actualBallCylinder_open x r a b
  have hC:Ωᶜ.Nonempty:=by
    refine ⟨(x,timeMake b),?_⟩
    intro h
    exact lt_irrefl _ ((actualBallCylinder_mem x r a b _).1 h).2.2
  unfold ContinuousAt
  apply tendsto_nhds_iff_seq_tendsto.2
  intro zj hConv
  let yj(j:ℕ):SpaceTime n:=if zj j∈Ω then zj j else z
  have hy(j:ℕ):yj j∈Ω:=by unfold yj;split_ifs <;> assumption
  have hIn:∀ᶠj in atTop,zj j∈Ω:=hConv.eventually (hΩ.mem_nhds hz)
  have he:yj=ᶠ[atTop] zj:=by filter_upwards [hIn] with j hj;simp [yj,hj]
  have hyConv:Tendsto yj atTop (𝓝 z):=tendsto_congr' he |>.2 hConv
  have h:=actual_backward_interior_exit_test hΩ hC hab
    (fun w hw=>((actualBallCylinder_mem x r a b w).1 hw).2) z hz yj hy hyConv φ
  have he':(actualBallCylinderSolution x r a b φ∘zj)=ᶠ[atTop]
      (fun j=>∫w,φ w∂caloricMeasure (wienerMeasure n) .backward Ω (yj j)):=by
    filter_upwards [hIn,he] with j hj hj'
    change (if zj j∈Ω then _ else φ (zj j))=_
    rw [if_pos hj,hj']
  have heZ:actualBallCylinderSolution x r a b φ z=
      ∫w,φ w∂caloricMeasure (wienerMeasure n) .backward Ω z:=by simp [actualBallCylinderSolution,hz,Ω]
  rw [heZ]
  exact (tendsto_congr' he').2 h

theorem actualBallCylinderSolution_parabolic_continuous {n:ℕ}(x:Spatial n){r a b:ℝ}
    (hr:0<r)(hab:a<b)(φ:SpaceTime n→ᵇℝ)(z:SpaceTime n)
    (hz:z∈actualBallCylinderParabolicBoundary x r a b):
    ContinuousAt (actualBallCylinderSolution x r a b φ) z:=by
  let Ω:=actualBallCylinder x r a b
  have hΩ:IsOpen Ω:=actualBallCylinder_open x r a b
  have hF:z∈frontier Ω:=by unfold Ω;rw [actualBallCylinder_frontier_partition x hr hab];exact Or.inl hz
  have hOut:z∉Ω:=(hΩ.frontier_eq.symm ▸ hF).2
  obtain ⟨wj,hwj,hwConv⟩:=mem_closure_iff_seq_limit.mp (frontier_subset_closure hF)
  unfold ContinuousAt
  apply tendsto_nhds_iff_seq_tendsto.2
  intro zj hConv
  let yj(j:ℕ):SpaceTime n:=if zj j∈Ω then zj j else wj j
  have hy(j:ℕ):yj j∈Ω:=by unfold yj;split_ifs;assumption;exact hwj j
  have hyConv:Tendsto yj atTop (𝓝 z):=by
    apply tendsto_def.2
    intro U hU
    filter_upwards [hConv.eventually hU,hwConv.eventually hU] with j hj hj'
    change yj j∈U
    unfold yj;split_ifs <;> assumption
  have hI:=actualBallCylinder_parabolic_test x hr hab z hz yj hy hyConv φ
  have hO: Tendsto (fun j=>φ (zj j)) atTop (𝓝 (φ z)):=φ.continuous.continuousAt.tendsto.comp hConv
  have heZ:actualBallCylinderSolution x r a b φ z=φ z:=by
    unfold actualBallCylinderSolution
    exact if_neg hOut
  rw [heZ]
  apply tendsto_def.2
  intro U hU
  filter_upwards [hI.eventually hU,hO.eventually hU] with j hj hj'
  change actualBallCylinderSolution x r a b φ (zj j)∈U
  by_cases h:zj j∈Ω
  · have he:yj j=zj j:=if_pos h
    unfold actualBallCylinderSolution
    rw [if_pos h]
    rwa [he] at hj
  · unfold actualBallCylinderSolution
    rwa [if_neg h]

theorem actualBallCylinderSolution_continuousOn {n:ℕ}(x:Spatial n){r a b:ℝ}
    (hr:0<r)(hab:a<b)(φ:SpaceTime n→ᵇℝ):
    ContinuousOn (actualBallCylinderSolution x r a b φ)
      (actualBallCylinder x r a b∪actualBallCylinderParabolicBoundary x r a b):=by
  intro z hz
  rcases hz with h|h
  · exact (actualBallCylinderSolution_interior_continuous x r hab φ z h).continuousWithinAt
  · exact (actualBallCylinderSolution_parabolic_continuous x hr hab φ z h).continuousWithinAt

theorem actualBallCylinderSolution_measurable {n:ℕ}(x:Spatial n){r a b:ℝ}
    (hr:0<r)(hab:a<b)(φ:SpaceTime n→ᵇℝ):
    Measurable (actualBallCylinderSolution x r a b φ):=by
  let Ω:=actualBallCylinder x r a b
  let U:=actualBallCylinderSolution x r a b φ
  have hU:ContinuousOn U Ω:=fun z hz=>
    (actualBallCylinderSolution_interior_continuous x r hab φ z hz).continuousWithinAt
  have he:U=Ω.piecewise U (fun z=>φ z):=by
    funext z
    by_cases hz:z∈Ω
    · simp [piecewise,hz]
    · simp [piecewise,hz,U,actualBallCylinderSolution,Ω]
  rw [show actualBallCylinderSolution x r a b φ=U from rfl,he]
  exact ContinuousOn.measurable_piecewise hU φ.continuous.continuousOn (actualBallCylinder_open x r a b).measurableSet

theorem actualBallCylinderParabolicBoundary_compact {n:ℕ}(x:Spatial n)(r a b:ℝ):
    IsCompact (actualBallCylinderParabolicBoundary x r a b):=by
  have h₁:IsCompact (closedBall x r×ˢ({a}:Set ℝ)):=IsCompact.prod (isCompact_closedBall x r) isCompact_singleton
  have h₂:IsCompact (sphere x r×ˢIcc a b):=IsCompact.prod (isCompact_sphere x r) isCompact_Icc
  exact (h₁.union h₂).image continuous_paraMake

theorem actualBallCylinderSolution_uniform_boundary {n:ℕ}(x:Spatial n){r a b:ℝ}
    (hr:0<r)(hab:a<b)(φ:SpaceTime n→ᵇℝ){ε:ℝ}(hε:0<ε):
    ∃δ>0,∀q∈actualBallCylinderParabolicBoundary x r a b,∀w:SpaceTime n,dist w q<δ→
      dist (actualBallCylinderSolution x r a b φ w) (φ q)<ε:=by
  let K:=actualBallCylinderParabolicBoundary x r a b
  let U:=actualBallCylinderSolution x r a b φ
  have hK:IsCompact K:=actualBallCylinderParabolicBoundary_compact x r a b
  have hEq(q:K):U q.val=φ q.val:=by
    have hOut:q.val∉actualBallCylinder x r a b:=by
      have hF:q.val∈frontier (actualBallCylinder x r a b):=by
        rw [actualBallCylinder_frontier_partition x hr hab];exact Or.inl q.2
      exact ((actualBallCylinder_open x r a b).frontier_eq.symm ▸ hF).2
    unfold U actualBallCylinderSolution
    exact if_neg hOut
  let V(q:K):Set (SpaceTime n):=
    interior ({w|dist (U w) (φ q.val)<ε/2}∩{w|dist (φ w) (φ q.val)<ε/2})
  have hV(q:K):q.val∈V q:=by
    apply mem_interior_iff_mem_nhds.2
    have hU:=actualBallCylinderSolution_parabolic_continuous x hr hab φ q.val q.2
    have h1:{w|dist (U w) (φ q.val)<ε/2}∈𝓝 q.val:=by
      have h:=hU.tendsto (ball_mem_nhds (U q.val) (half_pos hε))
      change U ⁻¹' ball (φ q.val) (ε/2)∈𝓝 q.val
      change U ⁻¹' ball (U q.val) (ε/2)∈𝓝 q.val at h
      rwa [hEq q] at h
    have h2:{w|dist (φ w) (φ q.val)<ε/2}∈𝓝 q.val:=
      φ.continuous.continuousAt.tendsto (ball_mem_nhds _ (half_pos hε))
    exact inter_mem h1 h2
  obtain ⟨δ,hδ,hLeb⟩:=lebesgue_number_lemma_of_metric hK (c:=V)
    (fun _=>isOpen_interior) (fun q hq=>mem_iUnion.2 ⟨⟨q,hq⟩,hV ⟨q,hq⟩⟩)
  refine ⟨δ,hδ,?_⟩
  intro q hq w hw
  obtain ⟨v,hv⟩:=hLeb q hq
  have hW:=interior_subset (hv hw)
  have hQ:=interior_subset (hv (mem_ball_self hδ))
  have h1:dist (U w) (φ v.val)<ε/2:=hW.1
  have h2:dist (φ v.val) (φ q)<ε/2:=by rw [dist_comm];exact hQ.2
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (by ring))


end Caloric.Actual
