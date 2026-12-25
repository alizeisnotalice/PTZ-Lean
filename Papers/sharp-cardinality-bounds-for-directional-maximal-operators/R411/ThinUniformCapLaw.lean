import R411.MainActualAssembly
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1500000

lemma common_ball_mass_probability {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} {c d : ℝ≥0∞}
    (hμ : ∀ x,μ (ball x r)=c) (hν : ∀ x,ν (ball x r)=d) : c=d := by
  let F (x y : X) : ℝ≥0∞ := if dist x y<r then 1 else 0
  have hF : Measurable (Function.uncurry F) := Measurable.ite (measurableSet_lt measurable_dist measurable_const) measurable_const measurable_const
  have h1 (x : X) : (∫⁻ y,F x y ∂ν)=d := by
    have H : F x=(ball x r).indicator (1:X→ℝ≥0∞) := by
      funext y
      simp [F,Set.indicator,dist_comm]
    rw [H,lintegral_indicator_one measurableSet_ball,hν]
  have h2 (y : X) : (∫⁻ x,F x y ∂μ)=c := by
    have H : (fun x=>F x y)=(ball y r).indicator (1:X→ℝ≥0∞) := by
      funext x
      simp [F,Set.indicator,mem_ball]
    rw [H,lintegral_indicator_one measurableSet_ball,hμ]
  have H := lintegral_lintegral_swap (μ:=μ) (ν:=ν) hF.aemeasurable
  simp_rw [h1,h2,lintegral_const,measure_univ,mul_one] at H
  exact H.symm

/-- True quantitative uniqueness of cap-uniform probability measures on
a compact metric homogeneous space. Invariance under a transitive
isometry group implies the hypotheses on ball masses; no Haar uniqueness
theorem is required. A local smoothing comparison uses the SAME cap
radius and the two positive measures. -/
theorem unique_probability_constant_balls {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ r>0,∃ c : ℝ≥0∞,∀ x,μ (ball x r)=c)
    (hν : ∀ r>0,∃ c : ℝ≥0∞,0<c ∧ ∀ x,ν (ball x r)=c) :
    μ=ν := by
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have hC : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hM : Measurable (fun x=>(f x:ℝ≥0∞)) := f.continuous.measurable.coe_nnreal_ennreal
  have hDiff : ∀ ε : ℝ≥0,0<ε→(∫⁻ x,(f x:ℝ≥0∞) ∂μ)≤(∫⁻ y,(f y:ℝ≥0∞) ∂ν)+ε ∧
       (∫⁻ y,(f y:ℝ≥0∞) ∂ν)≤(∫⁻ x,(f x:ℝ≥0∞) ∂μ)+ε := by
    intro ε hε
    obtain ⟨r,hr,hR⟩ := Metric.uniformContinuous_iff.mp hC (ε:ℝ) (by exact_mod_cast hε)
    obtain ⟨c,hc⟩ := hμ r hr
    obtain ⟨d,hd,hdLaw⟩ := hν r hr
    have he := common_ball_mass_probability μ ν hc hdLaw
    subst d
    have hcTop : c≠⊤ := by
      rw [← hc (Classical.choice (inferInstance : Nonempty X))]
      exact measure_ne_top _ _
    have hc0 : c≠0 := hd.ne'
    let K (x y : X) : ℝ≥0∞ := if dist x y<r then 1 else 0
    have hK : Measurable (Function.uncurry K) := Measurable.ite (measurableSet_lt measurable_dist measurable_const) measurable_const measurable_const
    have hKrow (x : X) : (∫⁻ y,K x y ∂ν)=c := by
      have H : K x=(ball x r).indicator (1:X→ℝ≥0∞) := by funext y; simp [K,Set.indicator,dist_comm]
      rw [H,lintegral_indicator_one measurableSet_ball,hdLaw]
    have hKcol (y : X) : (∫⁻ x,K x y ∂μ)=c := by
      have H : (fun x=>K x y)=(ball y r).indicator (1:X→ℝ≥0∞) := by funext x; simp [K,Set.indicator,mem_ball]
      rw [H,lintegral_indicator_one measurableSet_ball,hc]
    have hL (x y : X) : K x y*(f x:ℝ≥0∞)≤K x y*((f y:ℝ≥0∞)+(ε:ℝ≥0∞)) ∧
        K x y*(f y:ℝ≥0∞)≤K x y*((f x:ℝ≥0∞)+(ε:ℝ≥0∞)) := by
      by_cases h : dist x y<r
      · have H := hR h
        have H' : |(f x:ℝ)-(f y:ℝ)|<ε := by exact H
        have H1 : f x≤f y+ε := by exact_mod_cast (show (f x:ℝ)≤(f y:ℝ)+ε by linarith [(abs_lt.mp H').2])
        have H2 : f y≤f x+ε := by exact_mod_cast (show (f y:ℝ)≤(f x:ℝ)+ε by linarith [(abs_lt.mp H').1])
        simp [K,h,← ENNReal.coe_add,H1,H2]
      · simp [K,h]
    have hAx (x : X) : (∫⁻ y,K x y*(f x:ℝ≥0∞) ∂ν)=c*(f x:ℝ≥0∞) := by
      rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top,hKrow]
    have hAy (y : X) : (∫⁻ x,K x y*(f y:ℝ≥0∞) ∂μ)=c*(f y:ℝ≥0∞) := by
      rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top,hKcol]
    have hBx (x : X) : (∫⁻ y,K x y*((f x:ℝ≥0∞)+(ε:ℝ≥0∞)) ∂ν)=c*((f x:ℝ≥0∞)+(ε:ℝ≥0∞)) := by
      rw [lintegral_mul_const' _ _ (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,ENNReal.coe_ne_top⟩),hKrow]
    have hBy (y : X) : (∫⁻ x,K x y*((f y:ℝ≥0∞)+(ε:ℝ≥0∞)) ∂μ)=c*((f y:ℝ≥0∞)+(ε:ℝ≥0∞)) := by
      rw [lintegral_mul_const' _ _ (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,ENNReal.coe_ne_top⟩),hKcol]
    have HA := lintegral_mono (μ:=μ) (fun x=>lintegral_mono (μ:=ν) (fun y=>(hL x y).1))
    rw [lintegral_congr hAx,lintegral_lintegral_swap (hK.mul ((hM.comp measurable_snd).add measurable_const)).aemeasurable,
      lintegral_congr hBy,lintegral_const_mul' _ _ hcTop,lintegral_const_mul' _ _ hcTop,
      lintegral_add_left hM,lintegral_const,measure_univ,mul_one] at HA
    have HB := lintegral_mono (μ:=ν) (fun y=>lintegral_mono (μ:=μ) (fun x=>(hL x y).2))
    rw [lintegral_congr hAy,lintegral_lintegral_swap ((hK.comp measurable_swap).mul ((hM.comp measurable_snd).add measurable_const)).aemeasurable,
      lintegral_congr hBx,lintegral_const_mul' _ _ hcTop,lintegral_const_mul' _ _ hcTop,
      lintegral_add_left hM,lintegral_const,measure_univ,mul_one] at HB
    exact ⟨(ENNReal.mul_le_mul_left hc0 hcTop).mp HA,(ENNReal.mul_le_mul_left hc0 hcTop).mp HB⟩
  exact le_antisymm (ENNReal.le_of_forall_pos_le_add (fun ε hε _=>(hDiff ε hε).1))
    (ENNReal.le_of_forall_pos_le_add (fun ε hε _=>(hDiff ε hε).2))

end
end R411
