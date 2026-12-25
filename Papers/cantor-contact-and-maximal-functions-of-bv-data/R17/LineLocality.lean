import R17.LineOrdering

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

/-- The isolated points of an actual measurable or nonmeasurable subset of
the real line are countable. Uses genuinely disjoint open metric balls. -/
theorem line_isolated_countable (E:Set ℝ):
    {x∈E | ¬AccPt x (𝓟 E)}.Countable := by
  let N: Set ℝ:={x∈E | ¬AccPt x (𝓟 E)}
  have h (x:ℝ) (hx:x∈N):∃r:ℝ,0<r ∧ ∀y∈E, dist y x<r → y=x := by
    have hx' : ¬AccPt x (𝓟 E) := hx.2
    rw [accPt_iff_nhds] at hx'
    push_neg at hx'
    obtain ⟨U,hU,hU'⟩:=hx'
    obtain ⟨r,hr,hsub⟩:=Metric.mem_nhds_iff.mp hU
    exact ⟨r,hr,fun y hy hdist=>hU' y ⟨hsub hdist,hy⟩⟩
  choose! r hr hsep using h
  have hD : N.PairwiseDisjoint (fun x=>ball x (r x/2)) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hdist : dist y x<r x/2+r y/2 := by
      have h1:=mem_ball.mp hz
      have h2:=mem_ball.mp hz'
      have htri:=dist_triangle y z x
      rw [dist_comm y z] at htri
      linarith
    have h₁ : r x≤dist y x:=by
      by_contra! ht
      exact hxy.symm (hsep x hx y hy.1 ht)
    have h₂ : r y≤dist y x:=by
      by_contra! ht
      exact hxy (hsep y hy x hx.1 (by rwa [dist_comm]))
    linarith
  apply hD.countable_of_isOpen
  · exact fun _ _=>isOpen_ball
  · exact fun x hx=>⟨x,mem_ball_self (by linarith [hr x hx])⟩

/-- On a measurable set where two real Lipschitz functions agree, their
true derivatives agree ae in the restricted measure. The countable
exception of isolated points is removed, then unique derivative
within an accumulating set gives the identity. -/
theorem derivative_eqOn_ae {f g:ℝ→ℝ} {K K':ℝ≥0}
    (hf:LipschitzWith K f) (hg:LipschitzWith K' g)
    {E:Set ℝ} (hE:MeasurableSet E) (he:EqOn f g E) :
    (fun x=>deriv f x)=ᵐ[volume.restrict E] (fun x=>deriv g x) := by
  have hc:=line_isolated_countable E
  have hn : ∀ᵐ x ∂(volume:Measure ℝ).restrict E, x∉{x∈E|¬AccPt x (𝓟 E)} :=
    ae_restrict_of_ae (hc.ae_notMem volume)
  have h1 : ∀ᵐ x ∂(volume:Measure ℝ).restrict E,DifferentiableAt ℝ f x :=
    ae_restrict_of_ae (hf.ae_differentiableAt (μ:=volume))
  have h2 : ∀ᵐ x ∂(volume:Measure ℝ).restrict E,DifferentiableAt ℝ g x :=
    ae_restrict_of_ae (hg.ae_differentiableAt (μ:=volume))
  filter_upwards [hn,h1,h2,ae_restrict_mem hE] with x hx hfx hgx hmem
  have hacc : AccPt x (𝓟 E) := by
    by_contra h
    exact hx ⟨hmem,h⟩
  have hu := hacc.uniqueDiffWithinAt (𝕜:=ℝ)
  rw [←hfx.derivWithin hu,←hgx.derivWithin hu]
  exact derivWithin_congr he (he hmem)

end
end R17
