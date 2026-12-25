import R136.DyadicMeasureSelection
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma measure_restrict_neBot {d:ℕ} (μ:Measure (BVSpace d)) {E:Set (BVSpace d)} (hE:0<μ E):
    NeBot (ae (μ.restrict E)):=by
  rw [ae_neBot]
  intro h
  have H:=congrArg (fun μ:Measure (BVSpace d)=>μ univ) h
  simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at H
  exact hE.ne' H

/-- Select an actual polar-typical point, with a dyadic radius below any
prescribed starting scale, and quantitative normalized error budgets. -/
theorem actual_good_blowup_selection {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (G:PolarGradient univ u) {E:Set (BVSpace d)} (hE:MeasurableSet E) (hpos:0<G.mass E)
    {η:ℝ} (hη:0<η) (k₀:ℕ):
    ∃ (x:BVSpace d) (n:ℕ), x∈E ∧ k₀ ≤ n ∧ ‖G.polar x‖=1 ∧
      0<G.mass (closedBall x (fourRadius n)) ∧
      ((4:ℝ≥0∞)^(d+1))⁻¹*G.mass (closedBall x (fourRadius n)) ≤ G.mass (closedBall x (fourRadius (n+1))) ∧
      G.mass (Eᶜ∩closedBall x (fourRadius n))/G.mass (closedBall x (fourRadius n))<ENNReal.ofReal η ∧
      (∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂G.mass)/
        G.mass (closedBall x (fourRadius n))<ENNReal.ofReal η :=by
  let μ:=G.mass
  letI:IsFiniteMeasure μ:=⟨G.finite⟩
  letI:NeBot (ae (μ.restrict E)):=measure_restrict_neBot μ hpos
  have hP:=VitaliFamily.ae_tendsto_lintegral_enorm_sub_div_of_integrable (Besicovitch.vitaliFamily μ) (polarGradient_integrable G)
  have hPclosed:∀ᵐ x ∂μ,Tendsto (fun r=>
      (∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    filter_upwards [hP] with x hx
    simpa only [ofReal_norm_eq_enorm] using hx.comp (Besicovitch.tendsto_filterAt μ x)
  have hAll:∀ᵐ x ∂μ.restrict E,x∈E ∧ ‖G.polar x‖=1 ∧
      (∃ C:ℝ≥0∞,C≠⊤ ∧ ∀ᶠ n:ℕ in atTop,volume (closedBall x (fourRadius n)) ≤ C*μ (closedBall x (fourRadius n))) ∧
      (∃ᶠ n:ℕ in atTop,((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n)) ≤ μ (closedBall x (fourRadius (n+1)))) ∧
      Tendsto (fun r=>μ (Eᶜ∩closedBall x r)/μ (closedBall x r)) (𝓝[>] 0) (𝓝 (Eᶜ.indicator 1 x)) ∧
      Tendsto (fun r=>(∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x r)) (𝓝[>] 0) (𝓝 0) :=by
    filter_upwards [ae_restrict_mem (μ:=μ) hE,ae_restrict_of_ae G.polar_unit,
      ae_restrict_of_ae (measure_ratio_eventual_finite μ),ae_restrict_of_ae (measure_frequent_four_doubling μ),
      ae_restrict_of_ae (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hE.compl),ae_restrict_of_ae hPclosed] with x h1 h2 h3 h4 h5 h6
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  obtain ⟨x,hxE,hxunit,hxratio,hxdouble,hxEratio,hxpolar⟩:=hAll.exists
  have hxEratio':Tendsto (fun r=>μ (Eᶜ∩closedBall x r)/μ (closedBall x r)) (𝓝[>] 0) (𝓝 0):=by
    simpa [indicator_of_notMem (show x∉Eᶜ from fun h=>h hxE)] using hxEratio
  have hη':(0:ℝ≥0∞)<ENNReal.ofReal η:=ENNReal.ofReal_pos.mpr hη
  have hEsmall:∀ᶠ n:ℕ in atTop,μ (Eᶜ∩closedBall x (fourRadius n))/μ (closedBall x (fourRadius n))<ENNReal.ofReal η:=
    (hxEratio'.comp fourRadius_tends_pos).eventually (Iio_mem_nhds hη')
  have hPsmall:∀ᶠ n:ℕ in atTop,(∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x (fourRadius n))<ENNReal.ofReal η:=
    (hxpolar.comp fourRadius_tends_pos).eventually (Iio_mem_nhds hη')
  obtain ⟨C,hC,hCx⟩:=hxratio
  have hposN:∀ᶠ n:ℕ in atTop,0<μ (closedBall x (fourRadius n)):=by
    filter_upwards [hCx] with n hn
    by_contra! hn'
    have H:μ (closedBall x (fourRadius n))=0:=le_antisymm hn' (zero_le _)
    rw [H,mul_zero] at hn
    exact (measure_closedBall_pos volume x (fourRadius_pos n)).not_le hn
  have H:∀ᶠ n:ℕ in atTop,k₀ ≤ n ∧ 0<μ (closedBall x (fourRadius n)) ∧
      μ (Eᶜ∩closedBall x (fourRadius n))/μ (closedBall x (fourRadius n))<ENNReal.ofReal η ∧
      (∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x (fourRadius n))<ENNReal.ofReal η:=by
    filter_upwards [eventually_ge_atTop k₀,hposN,hEsmall,hPsmall] with n hn hn' hE' hP'
    exact ⟨hn,hn',hE',hP'⟩
  obtain ⟨n,hn,hnDouble⟩:=(hxdouble.and_eventually H).exists
  exact ⟨x,n,hxE,hnDouble.1,hxunit,hnDouble.2.1,hn,hnDouble.2.2.1,hnDouble.2.2.2⟩

end
end R136
