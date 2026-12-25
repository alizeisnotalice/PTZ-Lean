import R136.BVTraceCompact
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- At finite upper codimension-one density and any genuinely non-full
threshold, unnormalized BV rescalings are L1-precompact. The non-full
threshold anchors the otherwise uncontrolled additive constants. -/
theorem actualBV_trace_compact_subsequence {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (hn:∀ y,0≤u y) (G:PolarGradient univ u)
    (x:BVSpace (n+1)) {C ρ:ℝ} (hC:0<C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (t:ℝ) (m:LevelShape (n+1)) (hm:m≠.one)
    (hShape:Tendsto (levelShapeError (superlevelIndicator u t) x m) (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀ j,0<r j) (hrt:Tendsto r atTop (𝓝 0)):
    ∃ w:BVSpace (n+1)→ℝ,∃ ι:ℕ→ℕ,StrictMono ι ∧
      IntegrableOn w (ball 0 1) volume ∧
      Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) 1,
        ‖u (rescaleHomeo x (r (ι j)) (hr (ι j)).ne' y)-w y‖) atTop (𝓝 0):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  let V:=fun j=>rescaleDatum u x (r j) 1 0 (hr j).ne'
  let P:=fun j=>rescalePolarGradient hu G x (hr j) zero_lt_one 0
  have hEq(j:ℕ)(y:BVSpace (n+1)):V j y=u (rescaleHomeo x (r j) (hr j).ne' y):=by simp [V,rescaleDatum]
  have hVL(j:ℕ):LocallyIntegrable (V j) volume:=rescaleDatum_locallyIntegrable hu x (hr j) 1 0
  have hVN(j:ℕ)(y:BVSpace (n+1)):0≤V j y:=by rw [hEq];exact hn _
  let B:=ball (0:BVSpace (n+1)) 3
  let W:ℝ:=(volume B).toReal
  let Hm:ℝ:=∫ y in B,levelShapeFun m y
  let δ:ℝ:=(W-Hm)/2
  have hδ:0<δ:=div_pos (levelShapeFun_low_mass m hm (by norm_num:0<(3:ℝ))) (by norm_num)
  have hLimit:=levelShapeError_rescale_seq (superlevelIndicator_locallyIntegrable hu t) x m hShape r hr hrt (by norm_num:0<(3:ℝ))
  have hL:Tendsto (fun j=>∫ y in B,‖superlevelIndicator (V j) t y-levelShapeFun m y‖) atTop (𝓝 0):=by
    apply hLimit.congr
    intro j;congr 1;funext y
    simp only [superlevelIndicator,hEq]
  have hLev(j:ℕ):LocallyIntegrable (superlevelIndicator (V j) t) volume:=superlevelIndicator_locallyIntegrable (hVL j) t
  have hT:=localL1_integral_inner_tendsto (subset_refl B) (localIntegrable_ball (levelShapeFun_local m) 0 3)
    (fun j=>localIntegrable_ball (hLev j) 0 3) hL
  have hLow:∀ᶠ j in atTop,W-(∫ y in B,superlevelIndicator (V j) t y)≥δ:=by
    filter_upwards [hT.eventually (Iio_mem_nhds (show Hm<Hm+δ by linarith))] with j hj
    change _<Hm+δ at hj
    unfold δ at hj ⊢
    linarith
  have hSmall:∀ᶠ j in atTop,r j*4<ρ:=by
    have H:Tendsto (fun j=>r j*4) atTop (𝓝 0):=by simpa using hrt.mul_const (4:ℝ)
    exact H.eventually (Iio_mem_nhds hρ)
  let N:=C*4^n
  have hN:0≤N:=by unfold N;positivity
  let O:ℝ:=2^(n+1)*(2*3)*N
  let M:ℝ:=((max 0 t*W+O)/δ)*W
  have hM:0≤M:=by unfold M O W;positivity
  obtain ⟨j0,hj0⟩:=eventually_atTop.mp (hLow.and hSmall)
  have hVar(j:ℕ):(P (j+j0)).mass (ball 0 4)≤ENNReal.ofReal N:=
    normalizedBV_mass_bound hu G x (hr _) (by norm_num) hC
      (hUpper _ (mul_pos (hr _) (by norm_num)) (hj0 _ (by omega)).2)
  have hL1(j:ℕ):(∫ y in B,‖V (j+j0) y‖)≤M:=by
    apply mean_integral_bound_from_low_fraction (hVL _) (hVN _) (by norm_num) hδ
      (hj0 _ (by omega)).1
    exact normalizedBV_osc_bound (hVL _) (P _) (by norm_num) (by norm_num) hN (hVar j)
  obtain ⟨w,ι,hι,hw,hConv⟩:=bv_local_compactness (fun j=>V (j+j0)) (fun j=>hVL _) (fun j=>P _) 0
    (r:=1) (s:=3) (R:=4) (by norm_num) (by norm_num) hM hN hL1 hVar
  refine ⟨w,fun j=>ι j+j0,fun a b hab=>Nat.add_lt_add_right (hι hab) _,hw,?_⟩
  simpa only [hEq] using hConv

end
end R136
