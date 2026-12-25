import R506.SmoothLimit
open Set MeasureTheory Filter Topology
noncomputable section
namespace PTZ.R506
variable {ι : Type*} [Fintype ι] {d : ℕ}
local notation "V" => Phase d

/-- The integrals of any *signed* continuous density converge; there is
no positivity assumption on the integrand in the passage to analytic bodies. -/
theorem integral_smooth_limit {R h : ℝ} (hR : 0<R) (u : ι → V) (hu : ∀ i, ‖u i‖=1)
    (g : V → ℝ) (hg : Continuous g) :
    Tendsto (fun n : ℕ => ∫ z in smoothBody (n+1:ℝ) R h u, g z) atTop
      (𝓝 (∫ z in cutBody R h u, g z)) := by
  classical
  let K := cutBody R h u
  let U := fun n : ℕ => smoothBody (n+1:ℝ) R h u
  have hK : IsCompact K := cutBody_compact R h u
  have hU (n:ℕ) : MeasurableSet (U n) := (smoothBody_closed _ _ _ _).measurableSet
  have hsub (n:ℕ) : U n ⊆ K := smoothBody_subset (by positivity) hR u
  have ha : ∀ᵐ z : V, z ∉ frontier K :=
    measure_zero_iff_ae_notMem.mp ((cutBody_convex R h u).addHaar_frontier volume)
  have ht : Tendsto (fun n : ℕ => ∫ z, (U n).indicator g z) atTop
      (𝓝 (∫ z, K.indicator g z)) := by
    apply tendsto_integral_of_dominated_convergence (K.indicator (fun z => ‖g z‖))
    · intro n; exact hg.aestronglyMeasurable.indicator (hU n)
    · exact (integrable_indicator_iff hK.measurableSet).mpr (hg.norm.continuousOn.integrableOn_compact hK)
    · intro n; filter_upwards with z
      by_cases hz : z ∈ U n
      · simp [hz,hsub n hz]
      · by_cases hk : z∈K <;> simp [hz,hk]
    · filter_upwards [ha] with z hz
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      by_cases hk : z∈K
      · have hi : z ∈ interior K := by
          by_contra hn; exact hz ⟨subset_closure hk,hn⟩
        filter_upwards [interior_eventually R h hR u hu hi] with n hn
        have hx : z ∈ U n := hn
        simp [hk,hx]
      · filter_upwards with n
        have hx : z ∉ U n := fun hc => hk (hsub n hc)
        simp [hk,hx]
  simpa only [integral_indicator (hU _),integral_indicator hK.measurableSet,K,U] using ht

/-- Complete strictly convex real-analytic replacement for a finite-cap
cutoff at any fixed R. It retains a specified strict signed lower bound. -/
theorem analytic_replacement {R h b : ℝ} (hR : 1≤R) (hh : 0<h) (hhR : 4*h ≤ R)
    (u : ι → V) (hu : ∀ i, ‖u i‖=1) (g : V → ℝ) (hg : Continuous g)
    (hl : b < ∫ z in cutBody R h u, g z) :
    ∃ E : Set V, IsCompact E ∧ Convex ℝ E ∧ regularAnalyticPositive E ∧
      Metric.closedBall 0 (R-2*h) ⊆ E ∧ E ⊆ Metric.closedBall 0 R ∧ b < ∫ z in E, g z := by
  have ht := (integral_smooth_limit (by linarith) u hu g hg).eventually_const_lt hl
  obtain ⟨n,hs,hnum⟩ := ((eventual_innerBall hR hh hhR u hu).and ht).exists
  have hL : 0 < (n+1:ℝ) := by positivity
  let U := smoothBody (n+1:ℝ) R h u
  have hUK : U ⊆ cutBody R h u := smoothBody_subset hL (by linarith) u
  have hzero : (0:V) ∈ Metric.closedBall 0 (R-2*h) := by simp; linarith
  refine ⟨U, (cutBody_compact R h u).of_isClosed_subset (smoothBody_closed _ _ _ _) hUK,
    smooth_sublevel_convex hL _ _ _, smooth_regularAnalytic hL u (hs 0 hzero),?_,?_,hnum⟩
  · exact fun z hz => (hs z hz).le
  · exact hUK.trans inter_subset_left
end PTZ.R506
