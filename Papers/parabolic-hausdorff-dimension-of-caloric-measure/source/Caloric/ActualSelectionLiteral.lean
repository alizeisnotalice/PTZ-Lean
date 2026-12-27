import Caloric.ActualSelectionConditionalExhaustion
import Caloric.ActualSelectionGlobalDisplacement
import Mathlib.Analysis.PSeries

/-! Literal source selection lemma, for either original parameter
row and every actual probability entrance satisfying original base
absolute-continuity and Lq energy hypotheses already discharged for
the two concrete entrances. Uses the genuine common infinite clock
process; sums over actual measurable events, not a model. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1200000

lemma selection_summable_power_cost (c:ℝ){p:ℝ}(hp:p< -1):
    ∑'j:ℕ,ENNReal.ofReal (c*((j+1:ℕ):ℝ)^p)≠⊤:=by
  have h:Summable (fun j:ℕ=>((j:ℕ):ℝ)^p):=Real.summable_nat_rpow.mpr hp
  have h1:=((summable_nat_add_iff 1).mpr h).mul_left c
  exact h1.tsum_ofReal_lt_top.ne

theorem actual_selection_literal {M:ℕ}(hRow:M=43∨M=66)
    (η:Measure (SpaceTime 1))[IsProbabilityMeasure η](w₀:RenewalPhase)
    {θ γ E₀:ℝ}(hθ:0<θ)(hθ1:θ≤1)(hγ:0<γ)(hγ1:γ<1)(hE₀:0≤E₀)
    (hAll:actualLiteralPropTwoConclusion M (by omega:19≤M) η θ γ)
    (hBase:literalSourceStageEnergy M (by omega:19≤M) η 0 (1+θ)≤ENNReal.ofReal E₀):
    let ρ:=contractRho M
    let B:=2*sourceListK M
    let C:=renewalPhysicalCantor ρ
    let s:=selectionExponent M θ γ
    let A:=selectionLogPower θ
    let P:=η.prod (wienerMeasure 1)
    ∀ᵐw∂independentRenewalClockMeasure,
      let Zlim(v:SpaceTime 1×SpatialPath 1):=selectionLimitRecord B 1 C (w,v)
      let Q:=Prod.mk w⁻¹'selectionLimitBeforeSeven B 1 C
      let μ:=Measure.map Zlim (P.restrict Q)
      ∃σ:ℕ→Measure (SpaceTime 1),Monotone σ∧(∀N,σ N≤μ)∧
        (∀E:Set (SpaceTime 1),MeasurableSet E→(⨆N,σ N E)=μ E)∧
        ∀N,∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀z:SpaceTime 1,∀ r : ℝ, 0 < r → r < δ → 
          σ N (ball z r)≤ENNReal.ofReal (C*(r^s*(Real.log (Real.exp 1/r))^A)):=by
  dsimp
  let ρ:=contractRho M
  let B:=2*sourceListK M
  let C:=renewalPhysicalCantor ρ
  let s:=selectionExponent M θ γ
  let A:=selectionLogPower θ
  let P:=η.prod (wienerMeasure 1)
  let R(j:ℕ):=selectionRadius ρ j
  let a(j:ℕ):ℝ≥0∞:=ENNReal.ofReal (((j+1:ℕ):ℝ)^A*(R j)^s)
  let E(j:ℕ):=selectionCloseFailure B 1 C (j+1) (R j)
  let F(j:ℕ):=selectionStageBadBallEvent M (by omega:19≤M) η j (R j) (a j)
  have hM:19≤M:=by omega
  have hB:0<B:=by unfold B;have:=sourceListK_ge16 hM;omega
  have hρ:0<ρ:=(sourceListRho_bounds hM).1
  have hρ1:ρ<1:=by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith
  have hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  have hs:0≤s:=by
    unfold s selectionExponent
    have hL:log (1-γ)≤0:=log_nonpos (by linarith) (by linarith)
    have hD:0<(M:ℝ)*θ*log 2:=by positivity
    linarith [div_nonpos_of_nonpos_of_nonneg hL hD.le]
  have hA:0≤A:=by unfold A selectionLogPower;positivity
  have hE(j:ℕ):MeasurableSet (E j):=selectionCloseFailure_measurable hB (by norm_num) hC _ _
  have hF(j:ℕ):MeasurableSet (F j):=selectionStageBadBallEvent_measurable _ _ _ _ _ _
  have hES:∑'j,(independentRenewalClockMeasure.prod P) (E j)≠⊤:=by
    have hBound:∑'j,(independentRenewalClockMeasure.prod P) (E j)≤
      (∑'j:ℕ,ENNReal.ofReal (4096*√ρ*((j+1:ℕ):ℝ)^(-6:ℝ)))+
      (∑'j:ℕ,ENNReal.ofReal (2*((j+1:ℕ):ℝ)^(-8:ℝ))) :=by
      rw [←ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum (fun j=>actual_selection_close_failure_bound hRow η w₀ j (hAll (j+1)).1)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨selection_summable_power_cost (4096*√ρ) (by norm_num),
       selection_summable_power_cost 2 (by norm_num)⟩) hBound
  have hFS:∑'j,(independentRenewalClockMeasure.prod P) (F j)≠⊤:=by
    let c:=385*(8/((1/2:ℝ)^18))^θ*E₀
    have hBound:∑'j,(independentRenewalClockMeasure.prod P) (F j)≤
      ∑'j:ℕ,ENNReal.ofReal (c*((j+1:ℕ):ℝ)^(-6:ℝ)):=by
      apply ENNReal.tsum_le_tsum
      intro j
      change selectionFullLaw η (F j)≤_
      unfold F
      rw [actual_selection_stage_bad_ball_law]
      exact actual_selection_stage_bad_ball_decay hM η hθ hθ1 hγ hγ1 hE₀ hAll hBase j
    exact ne_top_of_le_ne_top (selection_summable_power_cost c (by norm_num)) hBound
  filter_upwards [actual_selection_conditional_bad_summable P independentRenewalClockMeasure hE hES,
    actual_selection_conditional_bad_summable P independentRenewalClockMeasure hF hFS] with w hwE hwF
  let Z(j:ℕ)(v:SpaceTime 1×SpatialPath 1):=selectionStageRecord B 1 C (j+1) (w,v)
  let Zlim(v:SpaceTime 1×SpatialPath 1):=selectionLimitRecord B 1 C (w,v)
  let Q:=Prod.mk w⁻¹'selectionLimitBeforeSeven B 1 C
  let W(j:ℕ):=Prod.mk w⁻¹'selectionStageBeforeSeven B 1 C (j+1)
  have hV:Measurable (Prod.mk w:SpaceTime 1×SpatialPath 1→RenewalListSample):=measurable_const.prodMk measurable_id
  have hQ:MeasurableSet Q:=hV (selectionLimitBeforeSeven_measurable hB (by norm_num) hC)
  have hZ(j:ℕ):Measurable (Z j):=(selectionStageRecord_measurable hB (by norm_num) hC _).comp hV
  have hZlim:Measurable Zlim:=(selectionLimitRecord_measurable hB (by norm_num) hC).comp hV
  have hW(j:ℕ):MeasurableSet (W j):=hV (selectionStageBeforeSeven_measurable hB (by norm_num) hC _)
  have hQW(j:ℕ):Q⊆W j:=preimage_mono (selectionStageBeforeSeven_of_limit hC (j+1))
  have hBallSum:∑'j,P {v|v∈Q∧a j<selectionStageLaw P (Z j) (W j) (ball (Z j v) (3*R j))}≠⊤:=by
    apply ne_top_of_le_ne_top hwF
    apply ENNReal.tsum_le_tsum
    intro j
    apply measure_mono
    intro v hv
    have hLaw:selectionStageLaw P (Z j) (W j)=
      actualSelectionStageKernel M hM η (j+1) (renewalFinitePrefix (j+1) w):=
      (actualSelectionStageSectionLaw_eq M hM η j w).trans (actualSelectionStageKernel_apply M hM η _ _).symm
    refine ⟨hQW j hv.1,?_⟩
    have h:=hv.2
    rw [hLaw] at h
    exact h
  exact actual_selection_section_retained P hQ Z Zlim hZ hZlim hW hQW hρ hρ1 hs hA hwE hBallSum

end Caloric.Actual
