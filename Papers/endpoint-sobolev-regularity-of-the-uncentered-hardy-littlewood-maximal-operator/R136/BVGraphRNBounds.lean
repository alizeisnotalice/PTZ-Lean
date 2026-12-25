import R136.BVGraphRN
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- On a bounded small-slope jump patch, the actual variation density
relative to normalized Hausdorff measure differs from jump height
by at most the exact Lipschitz distortion factor (1+K)^n. -/
theorem graph_jump_rn_bounds {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤u y) (G:PolarGradient univ u)
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A)
    (hJ:A⊆(strongContinuityLocus u)ᶜ)
    {R:ℝ} (hR:A⊆closedBall 0 R):
    ∀ᵐ x ∂(surfaceMeasure n).restrict A,
      BVJumpHeight G.mass x/(↑(1+K):ℝ≥0∞)^n≤(G.mass.restrict A).rnDeriv ((surfaceMeasure n).restrict A) x ∧
      (G.mass.restrict A).rnDeriv ((surfaceMeasure n).restrict A) x≤(↑(1+K):ℝ≥0∞)^n*BVJumpHeight G.mass x:=by
  letI:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let μ:=G.mass.restrict A
  let ν:=(surfaceMeasure n).restrict A
  letI:IsFiniteMeasure ν:=⟨by rw [Measure.restrict_apply_univ];exact graph_surface_bounded_finite B i hf hA hR⟩
  have hAC:μ≪ν:=((actualBV_mass_ac_hausdorff hu G).trans (hausdorff_ac_surfaceMeasure n)).restrict A
  have hRN:=Besicovitch.ae_tendsto_rnDeriv μ ν
  have hRNFin:=Measure.rnDeriv_lt_top μ ν
  filter_upwards [hRN,hRNFin,jumpHeight_density_restricted_ae hn hm hu hN G hAm hJ,
    graph_surface_asymptotic_bounds_ae B i hf hA hAm hR] with x hx hq hHeight hGraph
  obtain ⟨hh,hT⟩:=hHeight
  obtain ⟨g,hg,hG⟩:=hGraph
  let q:=μ.rnDeriv ν x
  let h:=BVJumpHeight G.mass x
  let L:ℝ:=1+(K:ℝ)
  let W:ℝ:=(unitVolume n).toReal
  have hL:0<L:=by unfold L;positivity
  have hW:0<W:=ENNReal.toReal_pos (unitVolume_pos n).ne' (unitVolume_ne_top n)
  let p:=fun r:ℝ=>(μ (closedBall x r)/ν (closedBall x r)).toReal
  have hp:Tendsto p (𝓝[>] 0) (𝓝 q.toReal):=
    (ENNReal.continuousAt_toReal hq.ne).tendsto.comp hx
  have hProd(r:ℝ):p r*((ν (closedBall x r)).toReal/r^n)=(μ (closedBall x r)).toReal/r^n:=by
    unfold p
    rw [ENNReal.toReal_div]
    by_cases h0:ν (closedBall x r)=0
    · rw [h0,hAC h0,ENNReal.toReal_zero];simp
    · have hne:(ν (closedBall x r)).toReal≠0:=ENNReal.toReal_ne_zero.mpr ⟨h0,measure_ne_top _ _⟩
      field_simp [hne]
  have hLow:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),p r*g r≤(μ (closedBall x r)).toReal/r^n:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [←hProd]
    exact mul_le_mul_of_nonneg_left (hG r hr).1 ENNReal.toReal_nonneg
  have hHigh:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),(μ (closedBall x r)).toReal/r^n≤p r*(L^n*W):=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [←hProd]
    exact mul_le_mul_of_nonneg_left (hG r hr).2 ENNReal.toReal_nonneg
  have H1:q.toReal*(W/L^n)≤h.toReal*W:=le_of_tendsto_of_tendsto (hp.mul hg) hT hLow
  have H2:h.toReal*W≤q.toReal*(L^n*W):=le_of_tendsto_of_tendsto hT (hp.mul_const _) hHigh
  have hLower:h.toReal/L^n≤q.toReal:=by
    apply (div_le_iff₀ (pow_pos hL n)).mpr
    apply le_of_mul_le_mul_right _ hW
    linarith [H2]
  have hUpper:q.toReal≤L^n*h.toReal:=by
    have H: q.toReal*W≤(h.toReal*W)*L^n:=by
      have H':=mul_le_mul_of_nonneg_right H1 (pow_nonneg hL.le n)
      have HE:q.toReal*(W/L^n)*L^n=q.toReal*W:=by field_simp [hL.ne']
      rwa [HE] at H'
    apply le_of_mul_le_mul_right _ hW
    linarith
  have hLReal: ((↑(1+K):ℝ≥0∞)^n).toReal=L^n:=by rw [ENNReal.toReal_pow,ENNReal.coe_toReal,NNReal.coe_add,NNReal.coe_one]
  have hLFin:((↑(1+K):ℝ≥0∞)^n)≠⊤:=ENNReal.pow_ne_top ENNReal.coe_ne_top
  change h/(↑(1+K):ℝ≥0∞)^n≤q ∧ q≤(↑(1+K):ℝ≥0∞)^n*h
  constructor
  · have H: h/(↑(1+K):ℝ≥0∞)^n≠⊤:=ENNReal.div_ne_top hh (by simp)
    apply (ENNReal.toReal_le_toReal H hq.ne).mp
    rwa [ENNReal.toReal_div,hLReal]
  · apply (ENNReal.toReal_le_toReal hq.ne (ENNReal.mul_ne_top hLFin hh)).mp
    rwa [ENNReal.toReal_mul,hLReal]

theorem graph_jump_measure_bounds {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀ y,0≤u y) (G:PolarGradient univ u)
    (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {f:BVSpace n→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f)
    {A:Set (BVSpace (n+1))} (hA:A⊆range (graphChart B i f)) (hAm:MeasurableSet A)
    (hJ:A⊆(strongContinuityLocus u)ᶜ) {R:ℝ} (hR:A⊆closedBall 0 R):
    ((↑(1+K):ℝ≥0∞)^n)⁻¹ • ((surfaceMeasure n).restrict A).withDensity (BVJumpHeight G.mass)≤G.mass.restrict A ∧
    G.mass.restrict A≤(↑(1+K):ℝ≥0∞)^n • ((surfaceMeasure n).restrict A).withDensity (BVJumpHeight G.mass):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let μ:=G.mass.restrict A
  let ν:=(surfaceMeasure n).restrict A
  letI:IsFiniteMeasure ν:=⟨by rw [Measure.restrict_apply_univ];exact graph_surface_bounded_finite B i hf hA hR⟩
  letI:IsFiniteMeasure μ:=⟨(Measure.restrict_le_self _).trans_lt G.finite⟩
  have hAC:μ≪ν:=((actualBV_mass_ac_hausdorff hu G).trans (hausdorff_ac_surfaceMeasure n)).restrict A
  have H:=graph_jump_rn_bounds hn hm hu hN G B i hf hA hAm hJ hR
  have hEq:ν.withDensity (μ.rnDeriv ν)=μ:=Measure.withDensity_rnDeriv_eq μ ν hAC
  let C:ℝ≥0∞:=(↑(1+K))^n
  change C⁻¹ • ν.withDensity (BVJumpHeight G.mass)≤μ ∧ μ≤C • ν.withDensity (BVJumpHeight G.mass)
  rw [←withDensity_smul C⁻¹ (BVJumpHeight_measurable G.mass),←withDensity_smul C (BVJumpHeight_measurable G.mass),←hEq]
  constructor
  · apply withDensity_mono
    filter_upwards [H] with x hx
    change C⁻¹*BVJumpHeight G.mass x≤_
    simpa [div_eq_mul_inv,mul_comm] using hx.1
  · apply withDensity_mono
    filter_upwards [H] with x hx
    exact hx.2

end
end R136
