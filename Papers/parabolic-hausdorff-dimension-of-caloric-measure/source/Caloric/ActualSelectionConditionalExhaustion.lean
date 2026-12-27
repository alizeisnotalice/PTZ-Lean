import Caloric.ActualSelectionGlobalBadBall
import Caloric.ActualSelectionGauge

/-! Fubini and first Borel--Cantelli for the same common infinite
environment. Restrict to genuine limit contacts before seven, then
retain good events. This does not condition/reweight the Wiener
law; every retained measure is a submeasure of the actual contact law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric
set_option maxHeartbeats 1000000

theorem actual_selection_conditional_bad_summable {X W:Type*}[MeasurableSpace X][MeasurableSpace W]
    (P:Measure X)[IsFiniteMeasure P](Q:Measure W)[IsFiniteMeasure Q]
    {E:ℕ→Set (W×X)}(hE:∀j,MeasurableSet (E j))(hSum:∑'j,(Q.prod P) (E j)≠⊤):
    ∀ᵐw∂Q,∑'j,P (Prod.mk w⁻¹'E j)≠⊤:=by
  let F(j:ℕ)(w:W):ℝ≥0∞:=P (Prod.mk w⁻¹'E j)
  have hF(j:ℕ):Measurable (F j):=measurable_measure_prodMk_left (hE j)
  have hTot:Measurable (fun w=>∑'j,F j w):=Measurable.tsum hF
  have hI:(∫⁻w,∑'j,F j w∂Q)≠⊤:=by
    rw [lintegral_tsum (fun j=>(hF j).aemeasurable)]
    simpa only [F,Measure.prod_apply (hE _)] using hSum
  filter_upwards [ae_lt_top hTot hI] with w hw
  exact hw.ne

/-- All deterministic environment sections satisfy the geometric
retained bound, provided their two physical bad-event masses are
summable. Here Q is the true before-seven limit restriction. -/
theorem actual_selection_section_retained
    {X:Type*}[MeasurableSpace X](P:Measure X)[IsFiniteMeasure P]
    {Q:Set X}(hQ:MeasurableSet Q)(Z:ℕ→X→SpaceTime 1)(Zlim:X→SpaceTime 1)
    (hZ:∀j,Measurable (Z j))(hZlim:Measurable Zlim){W:ℕ→Set X}
    (hW:∀j,MeasurableSet (W j))(hQW:∀j,Q⊆W j)
    {ρ s A:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(hs:0≤s)(hA:0≤A)
    (hClose:∑'j,P {x|x∈Q∧selectionRadius ρ j/8<dist (Zlim x) (Z j x)}≠⊤)
    (hBall:∑'j,P {x|x∈Q∧
      ENNReal.ofReal (((j+1:ℕ):ℝ)^A*(selectionRadius ρ j)^s)<
      selectionStageLaw P (Z j) (W j) (ball (Z j x) (3*selectionRadius ρ j))}≠⊤):
    ∃σ:ℕ→Measure (SpaceTime 1),Monotone σ∧
      (∀N,σ N≤Measure.map Zlim (P.restrict Q))∧
      (∀E:Set (SpaceTime 1),MeasurableSet E→(⨆N,σ N E)=Measure.map Zlim (P.restrict Q) E)∧
      ∀N,∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀z:SpaceTime 1,∀ r : ℝ, 0 < r → r < δ → 
        σ N (ball z r)≤ENNReal.ofReal (C*(r^s*(Real.log (Real.exp 1/r))^A)):=by
  let μ:=P.restrict Q
  let R(j:ℕ):ℝ:=selectionRadius ρ j
  let a(j:ℕ):ℝ≥0∞:=ENNReal.ofReal (((j+1:ℕ):ℝ)^A*(R j)^s)
  let G(j:ℕ):Set X:=selectionStageGood μ (Z j) Zlim (W j) (R j) (a j)
  let E(j:ℕ):Set X:={x|x∈Q∧R j/8<dist (Zlim x) (Z j x)}
  let F(j:ℕ):Set X:={x|x∈Q∧a j<selectionStageLaw P (Z j) (W j) (ball (Z j x) (3*R j))}
  have hG(j:ℕ):MeasurableSet (G j):=selectionStageGood_measurable μ (hZ j) hZlim (hW j) _ _
  have hLe(j:ℕ):μ (G j)ᶜ≤P (E j)+P (F j):=by
    rw [Measure.restrict_apply (hG j).compl]
    apply (measure_mono (show (G j)ᶜ∩Q⊆E j∪F j from by
      intro x hx
      by_cases hc:R j/8<dist (Zlim x) (Z j x)
      · exact Or.inl ⟨hx.2,hc⟩
      · right
        refine ⟨hx.2,?_⟩
        by_contra! hb
        have hstage:selectionStageLaw μ (Z j) (W j)≤selectionStageLaw P (Z j) (W j):=by
          unfold selectionStageLaw
          exact Measure.map_mono (Measure.restrict_mono le_rfl Measure.restrict_le_self) (hZ j)
        exact hx.1 ⟨hQW j hx.2,le_of_not_gt hc,(hstage _).trans hb⟩)).trans
      (measure_union_le _ _)
  have hFin:∑'j,μ (G j)ᶜ≠⊤:=by
    have hBound:∑'j,μ (G j)ᶜ≤(∑'j,P (E j))+(∑'j,P (F j)):=by
      rw [←ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum hLe
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hClose,hBall⟩) hBound
  let σ(N:ℕ):Measure (SpaceTime 1):=Measure.map Zlim (μ.restrict (selectionRetained G N))
  obtain ⟨hMon,hDom,hEx⟩:=actual_selection_output_exhausts μ hZlim hG hFin
  refine ⟨σ,hMon,hDom,hEx,?_⟩
  intro N
  exact actual_selection_retained_gauge μ Z Zlim W hZ hZlim hW hρ hρ1 hs hA N

end Caloric.Actual
