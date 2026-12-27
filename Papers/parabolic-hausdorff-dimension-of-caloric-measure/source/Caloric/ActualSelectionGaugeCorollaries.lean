import Caloric.ActualSourceBoundedRegular

/-! Literal null-set portion of the selection lemma and all-poles
block lemma. The full retained exhaustion is already verified; this
module explicitly records its true Hausdorff-gauge consequence, not
just the ball estimate, and the exact reference dominance on the
same selected block. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem actual_exhausted_gauge_ac {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    (μ:Measure X)(σ:ℕ→Measure X)(hEx:μ≪Measure.sum σ){s A:ℝ}(hs:0<s)(hA:0≤A)
    (hBall:∀N,∃C δ:ℝ,0<C∧0<δ∧∀x:X,∀ r : ℝ, 0 < r → r < δ →
      σ N (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r)):
    μ≪sourceGaugeHausdorff s A:=by
  apply hEx.trans
  refine Measure.AbsolutelyContinuous.mk ?_
  intro E hE h0
  rw [Measure.sum_apply _ hE]
  apply ENNReal.tsum_eq_zero.mpr
  intro N
  obtain ⟨C,δ,hC,hδ,hB⟩:=hBall N
  exact (actualSourceGauge_ball_ac (σ N) hs hA hC hδ hB) h0

theorem actual_selection_literal_gauge {M:ℕ}(hRow:M=43∨M=66)
    (η:Measure (SpaceTime 1))[IsProbabilityMeasure η](w₀:RenewalPhase)
    {θ γ E₀:ℝ}(hθ:0<θ)(hθ1:θ≤1)(hγ:0<γ)(hγ1:γ<1)(hE₀:0≤E₀)
    (hAll:actualLiteralPropTwoConclusion M (by omega:19≤M) η θ γ)
    (hBase:literalSourceStageEnergy M (by omega:19≤M) η 0 (1+θ)≤ENNReal.ofReal E₀):
    let B:=2*sourceListK M
    let C:=renewalPhysicalCantor (contractRho M)
    ∀ᵐw∂independentRenewalClockMeasure,
      let Ω:=renewalInfiniteDomain B 1 w C
      let hΩ:=renewalInfiniteDomain_open B 1 w
        (renewalPhysicalCantor_compact (sourceListRho_bounds (by omega:19≤M)).1.le
          (by have h:=(sourceListRho_bounds (by omega:19≤M)).2.1;norm_num at h;linarith)).isClosed
      ((η.bind (actualPhysicalHitKernel hΩ)).restrict {z|timeValue z.2<7})≪
        sourceGaugeHausdorff (selectionExponent M θ γ) (selectionLogPower θ):=by
  dsimp only
  have hSel:=actual_selection_literal hRow η w₀ hθ hθ1 hγ hγ1 hE₀ hAll hBase
  let B:=2*sourceListK M
  let C:=renewalPhysicalCantor (contractRho M)
  have hB:0<B:=by unfold B;have:=sourceListK_ge16 (by omega:19≤M);omega
  have hρ:0<contractRho M:=(sourceListRho_bounds (by omega:19≤M)).1
  have hρ1:contractRho M<1:=by have h:=(sourceListRho_bounds (by omega:19≤M)).2.1;norm_num at h;linarith
  have hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  have hs:0<selectionExponent M θ γ:=by linarith [selectionExponent_gt_two (by omega:0<M) hθ hγ hγ1]
  have hA:0≤selectionLogPower θ:=by unfold selectionLogPower;positivity
  filter_upwards [hSel] with w hw
  dsimp only at hw
  rw [actualSelectionLimitLaw_eq hB (by norm_num:0<(1:ℝ≥0)) hC w η] at hw
  obtain ⟨σ,hMono,hDom,hEx,hBall⟩:=hw
  refine actual_exhausted_gauge_ac _ σ (actualGauge_exhaustion_ac _ σ hEx) hs hA ?_
  intro N
  obtain ⟨C,hC,δ,hδ,hBound⟩:=hBall N
  exact ⟨C,δ,hC,hδ,hBound⟩

theorem actual_source_allpoles_block_gauge:
    ∃w:IndependentRenewalClocks,∀c:Clock,∀z∉sourceAllPoleBlock w,
      caloricMeasure (wienerMeasure 1) c (sourceAllPoleBlock w)ᶜ z≪sourceAllPoleReference w c∧
      sourceAllPoleReference w c≪sourceGaugeHausdorff sourceAllPoleS sourceAllPoleA:=by
  obtain ⟨w,σ,hEx,hBall⟩:=actual_source_allpole_selected_block
  exact ⟨w,fun c z hz=>⟨sourceAllPoleReference_ac w c hz,
    actual_exhausted_gauge_ac _ (σ c) (hEx c) sourceAllPoleS_pos sourceAllPoleA_nonneg (hBall c)⟩⟩

end Caloric.Actual
