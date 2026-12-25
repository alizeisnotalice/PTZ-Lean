import R136.BVTraceReceiver
import R136.BVCutoffPolar
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

theorem actualBV_nonnegative_step_ae {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:Integrable u volume) (hN:∀y,0≤u y) (G:PolarGradient univ u):
    ∀ᵐ x ∂μH[(n:ℝ)],∃ a b:ℝ,∃ e:BVSpace (n+1),‖e‖=1 ∧ a≤b ∧
      Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨t,hDense,hL⟩:=levelShapeError_ae hn hm hu.locallyIntegrable G
  have hInf:∀ᵐ x ∂μH[(n:ℝ)],x∉approxPlusInfinity u:=by
    rw [ae_iff];simpa only [mem_setOf_eq,not_not] using actualBV_plusInfinity_hausdorff_null hm hu G
  filter_upwards [hL,hInf,hausdorff_ae_finite_upper_density G.mass n] with x hxL hxI hxD
  choose m hShape using hxL
  obtain ⟨C,hC,ρ,hρ,hUpper⟩:=hxD
  have h0:∃ i:RationalInterval,m i≠.one:=by
    by_contra! h
    apply hxI
    intro a
    obtain ⟨i,hi1,hi2⟩:=hDense a (a+1) (by linarith)
    have H:=hShape i
    rw [h i] at H
    have H':strongApproxValue (superlevelIndicator u (t i)) x 1:=H
    exact strong_indicator_one_of_le (superlevel_mono u hi1.le)
      (fun y=>(superlevel_bounds u (t i) y).2) (fun y=>(superlevel_bounds u a y).2) H'
  obtain ⟨i0,hi0⟩:=h0
  let r:=fun j:ℕ=>1/((j:ℝ)+1)
  have hr(j:ℕ):0<r j:=by unfold r;positivity
  have hrt:Tendsto r atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨w,τ,hτ,hw,hwI,hConv⟩:=actualBV_subsequence_compatible hu.locallyIntegrable hN G x hC hρ hUpper
    t m hShape i0 hi0 r hr hrt
  have hOrder(i j:RationalInterval)(hij:t i≤t j):∀ᵐ y ∂volume.restrict (ball (0:BVSpace (n+1)) 1),
      levelShapeFun (m j) y≤levelShapeFun (m i) y:=
    actual_superlevel_order_limit hij (fun j=>affine_localIntegrable hu.locallyIntegrable x (hr j))
      (levelShapeError_rescale_seq (superlevelIndicator_locallyIntegrable hu.locallyIntegrable (t i)) x (m i) (hShape i) r hr hrt (by norm_num))
      (levelShapeError_rescale_seq (superlevelIndicator_locallyIntegrable hu.locallyIntegrable (t j)) x (m j) (hShape j) r hr hrt (by norm_num))
  have hStep:∃ a b:ℝ,∃ e:BVSpace (n+1),‖e‖=1 ∧ a≤b ∧
      CompatibleLevels t m (fun y=>if y∈highHalf 0 e then b else a):=by
    rcases compatible_levels_step hDense hOrder hw with ⟨a,hA⟩|⟨a,b,e,he,hab,hAB⟩
    · refine ⟨a,a,EuclideanSpace.single 0 1,by simp,le_rfl,?_⟩
      unfold CompatibleLevels at hw ⊢
      filter_upwards [hw,hA] with y hy hY
      rw [hY] at hy
      simpa using hy
    · refine ⟨a,b,e,he,hab,?_⟩
      unfold CompatibleLevels at hw ⊢
      filter_upwards [hw,hAB] with y hy hY
      rw [hY] at hy
      exact hy
  obtain ⟨a,b,e,he,hab,hS⟩:=hStep
  exact ⟨a,b,e,he,hab,actualBV_compatible_full_step hu.locallyIntegrable hN G x hC hρ hUpper
    t m hDense hShape i0 hi0 e hS⟩

lemma actual_step_error_eventuallyEq {d:ℕ} {u v:BVSpace d→ℝ} {x:BVSpace d}
    (hEq:u=ᶠ[𝓝 x]v) (a b:ℝ) (e:BVSpace d)
    (hT:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>posBallAvg (stepError v a b x e) x r) (𝓝[>] 0) (𝓝 0):=by
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.mp hEq
  apply hT.congr'
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  unfold posBallAvg
  congr 1
  apply setLIntegral_congr_fun measurableSet_ball
  exact Eventually.of_forall fun y hy=>by unfold stepError;rw [hE (ball_subset_ball hr.2.le hy)]

/-- The actual complete strong-trace structure theorem for locally
integrable nonnegative data with finite global variation. The input
need not be in L1, as the maximal output often is not. -/
theorem actualBV_nonnegative_local_step_ae {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀y,0≤u y) (G:PolarGradient univ u):
    ∀ᵐ x ∂μH[(n:ℝ)],∃ a b:ℝ,∃ e:BVSpace (n+1),‖e‖=1 ∧ a≤b ∧
      Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0):=by
  let ν:Measure (BVSpace (n+1)):=μH[(n:ℝ)]
  have H(k:ℕ):∀ᵐ x ∂ν,x∈ball (0:BVSpace (n+1)) ((k:ℝ)+1)→∃ a b:ℝ,∃ e:BVSpace (n+1),‖e‖=1 ∧ a≤b ∧
      Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0):=by
    obtain ⟨φ,hφ,hK,_,hRange,hOne⟩:=compact_smooth_cutoff
      (isCompact_closedBall (0:BVSpace (n+1)) ((k:ℝ)+1)) isOpen_univ (subset_univ _)
    obtain ⟨P,_⟩:=actualBV_compact_cutoff hu G hφ hK
    have hI:=compact_cutoff_integrable hu hφ.continuous hK
    filter_upwards [actualBV_nonnegative_step_ae hn (hφ.continuous.measurable.mul hm) hI
      (fun y=>mul_nonneg (hRange y).1 (hN y)) P] with x hx hxB
    obtain ⟨a,b,e,he,hab,hT⟩:=hx
    have hEq:(fun y=>φ y*u y)=ᶠ[𝓝 x]u:=by
      filter_upwards [isOpen_ball.mem_nhds hxB] with y hy
      rw [hOne y (ball_subset_closedBall hy),one_mul]
    exact ⟨a,b,e,he,hab,actual_step_error_eventuallyEq hEq a b e hT⟩
  filter_upwards [ae_all_iff.mpr H] with x hx
  obtain ⟨k,hk⟩:=exists_nat_gt (‖x‖)
  exact hx k (by rw [mem_ball,dist_zero_right];linarith)

end
end R136
