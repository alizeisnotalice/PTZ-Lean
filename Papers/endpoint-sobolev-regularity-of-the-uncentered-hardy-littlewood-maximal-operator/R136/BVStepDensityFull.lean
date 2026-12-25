import R136.BVStepPolarAlign
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- All radii, not just a subsequence: actual jump-height times n-ball
volume is the perimeter density. -/
theorem actual_step_mass_density_full {n:ℕ} [Nonempty (Fin n)] {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x:BVSpace (n+1))
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {a b:ℝ} (hab:a<b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x (B i)) x r) (𝓝[>] 0) (𝓝 0))
    {C ρ:ℝ} (hC:0<C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (hMass:∀ t:ℝ,0<t→0<G.mass (closedBall x t))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-B i‖ ∂G.mass)/G.mass (closedBall x t))
      (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>(G.mass (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 ((b-a)*(unitVolume n).toReal)):=by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro r hR
  have hSmall:∀ᶠ j in atTop,0<r j ∧ 4*r j<ρ:=by
    have H:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 (ρ/4):=Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hR.eventually H] with j hj
    exact ⟨hj.1,by linarith [hj.2]⟩
  obtain ⟨j0,hj0⟩:=eventually_atTop.mp hSmall
  let R:=fun j=>r (j+j0)
  have hRT:Tendsto R atTop (𝓝 0):=(hR.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat j0)
  exact (tendsto_add_atTop_iff_nat j0).mp (actual_step_mass_density_seq hu G x B i hab hE hC hρ hUpper hMass hRatio
    R (fun j=>(hj0 _ (by omega)).1) hRT (fun j=>(hj0 _ (by omega)).2))

/-- At Hausdorff-typical genuine jump points, every actual two-valued
step model has the distributional polar normal, and exact density of
actual variation (not merely an upper comparison). -/
theorem actualBV_jump_polar_density_hausdorff_ae {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∀ᵐ x ∂μH[(n:ℝ)],∀ (a b:ℝ)(e:BVSpace (n+1)),‖e‖=1→a<b→
      Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)→
      G.polar x=e ∧ Tendsto (fun r:ℝ=>(G.mass (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 ((b-a)*(unitVolume n).toReal)):=by
  letI:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let Q:=fun x:BVSpace (n+1)=>‖G.polar x‖=1 ∧
    (∀ t:ℝ,0<t→0<G.mass (closedBall x t)) ∧
    Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂G.mass)/
        G.mass (closedBall x t)) (𝓝[>] 0) (𝓝 0)
  have hQ:∀ᵐ x ∂G.mass,Q x:=by
    filter_upwards [polar_reduced_orientation_ae G,actual_polar_ratio_ae G] with x hx hr
    exact ⟨hx.1,hx.2.1,hr⟩
  let S:=actualJumpSet u∩{x|¬Q x}
  have hS:G.mass S=0:=measure_mono_null inter_subset_right (ae_iff.mp hQ)
  have HS:μH[(n:ℝ)] S=0:=actualJumpSet_hausdorff_null_of_mass_null hm hu G inter_subset_left hS
  have hAE:∀ᵐ x ∂μH[(n:ℝ)],x∉S:=by rw [ae_iff];simpa only [mem_setOf_eq,not_not] using HS
  filter_upwards [hAE,hausdorff_ae_finite_upper_density G.mass n] with x hx hxU a b e he hab hE
  have hJ:x∈actualJumpSet u:=⟨a,b,e,he,hab,hE⟩
  have hQ':Q x:=by by_contra h;exact hx ⟨hJ,h⟩
  obtain ⟨hν,hM,hRatio⟩:=hQ'
  obtain ⟨C,hC,ρ,hρ,hUpper⟩:=hxU
  obtain ⟨B,hB⟩:=basis_with_unit_direction e he 0
  rw [←hB] at hE ⊢
  have heq:=actual_step_polar_alignment hu G x (G.polar x) hν B 0 hab hE hC hρ hUpper hM hRatio
  refine ⟨heq,?_⟩
  rw [heq] at hRatio
  exact actual_step_mass_density_full hu G x B 0 hab hE hC hρ hUpper hM hRatio

end
end R136
