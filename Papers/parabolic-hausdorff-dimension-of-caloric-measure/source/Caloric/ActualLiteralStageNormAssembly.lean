import Caloric.ActualPropTwoPositiveAssembly
import Caloric.ActualRenewalIsolatedFamilyEnergy
import Caloric.ActualRenewalVariationStrong

/-! Assemble literal stage from independently proved physical
positive component norms and dominating measure. This does
not posit output AC; the canonical actual conditional law is
recovered from the positive density domination. Keeping the
output norm form avoids repeating interpolation on actual
correction kernels. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1200000
variable {W E I:Type*}[MeasurableSpace W][MeasurableSpace E][Countable E][MeasurableSingletonClass E]
  [Fintype I]

theorem actualLiteralStage_norm_assembly
    (μ:Measure W)[IsFiniteMeasure μ](κ:Kernel W (ℝ×E))[IsFiniteKernel κ]
    [MeasurableSpace.CountableOrCountablyGenerated W (ℝ×E)]
    {q:ℝ}(hq:1<q){Eprev c Ciso:ℝ≥0∞}(hc:c≤1)
    (iso:W×(ℝ×E)→ℝ≥0∞)(hIso:Measurable iso)
    (hIsoN:actualPositiveNorm (μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))) q iso
      ≤Ciso*Eprev^(1/q:ℝ))
    (R:I→Measure (W×(ℝ×E)))(B:I→ℝ≥0∞)
    (hEach:∀i,∃g:W×(ℝ×E)→ℝ≥0∞,Measurable g∧
      R i=(μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))).withDensity g∧
      actualPositiveNorm (μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))) q g≤B i*Eprev^(1/q:ℝ))
    (hDom:μ⊗ₘκ≤(μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))).withDensity iso+Measure.sum R)
    (hBudget:Ciso+(∑i,B i)≤c):
    (∀ᵐw∂μ,κ.fst w≪(volume:Measure ℝ))∧
      (∫⁻w,actualGroupTimeEnergy κ w q∂μ)≤c*Eprev:=by
  classical
  let ν:=μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))
  let P:=μ⊗ₘκ
  letI:SigmaFinite ν:=by unfold ν;infer_instance
  letI:IsFiniteMeasure P:=by unfold P;infer_instance
  let J:=W×(ℝ×E)
  have hq0:0<q:=zero_lt_one.trans hq
  choose g hg hgEq hgN using hEach
  let G:=∑i,g i
  have hG:Measurable G:=by
    unfold G
    simpa only [←Finset.sum_apply] using (Finset.measurable_sum Finset.univ (fun i _=>hg i))
  have hAll:P≤ν.withDensity (iso+G):=by
    change P≤ν.withDensity iso+Measure.sum R at hDom
    rw [show R=(fun i=>ν.withDensity (g i)) from funext hgEq] at hDom
    rw [actual_finite_sum_density ν g hg] at hDom
    exact hDom.trans_eq (withDensity_add_left hIso _).symm
  obtain ⟨v,hv,he,hNorm⟩:=actualPositiveNorm_of_domination ν P (iso+G) (hIso.add hG) hAll hq0
  have hUnique:=actualLabeledHit_density_unique μ κ v hv he
  have hN:actualPositiveNorm ν q v≤c*Eprev^(1/q:ℝ):=by
    calc
      _≤actualPositiveNorm ν q (iso+G):=hNorm
      _≤actualPositiveNorm ν q iso+actualPositiveNorm ν q G:=actualPositiveNorm_add ν hq.le hIso hG
      _≤actualPositiveNorm ν q iso+∑i,actualPositiveNorm ν q (g i):=
        add_le_add le_rfl (actualPositiveNorm_finset_sum ν hq.le Finset.univ g hg)
      _≤Ciso*Eprev^(1/q:ℝ)+∑i,B i*Eprev^(1/q:ℝ):=
        add_le_add hIsoN (Finset.sum_le_sum (fun i _=>hgN i))
      _=(Ciso+∑i,B i)*Eprev^(1/q:ℝ):=by rw [←Finset.sum_mul,←add_mul]
      _≤c*Eprev^(1/q:ℝ):=mul_le_mul_left hBudget _
  refine ⟨hUnique.1,?_⟩
  have hEnergy:actualPositiveEnergy ν q (actualLabelTimeDensity κ)=actualPositiveEnergy ν q v:=
    lintegral_congr_ae (hUnique.2.mono (fun z hz=>congrArg (fun a:ℝ≥0∞=>a^q) hz))
  rw [actualGroupTimeEnergy_global_eq,hEnergy]
  exact actualPositiveEnergy_contract hq.le hc hN

end Caloric.Actual
