import Caloric.ActualLabelEnergyContraction
import Caloric.ActualJointSlicedInterpolation

/-! Exact assembly of Proposition2: actual isolated output plus
finitely many positive correction joint measures. All corrections
receive the same true adapted input powers on their respective
physical joint measures, and the output target is the literal
finite hit kernel on clock×time×count. No density is assumed at
the new stage. Physical operator hypotheses must be separately
proved; this is a source-only assembly receiver. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

variable {X W E I:Type*}
  [MeasurableSpace X][StandardBorelSpace X][Nonempty X]
  [MeasurableSpace W][MeasurableSpace E][Countable E][MeasurableSingletonClass E][Fintype I]

/-- Finite positive component domination after interpolation,
using actual canonical output density rather than an assumed
absolute continuous conditional time law. -/
theorem actualPropTwo_positive_assembly
    (μ:Measure W)[IsFiniteMeasure μ](κ:Kernel W (ℝ×E))[IsFiniteKernel κ]
    [MeasurableSpace.CountableOrCountablyGenerated W (ℝ×E)]
    (νin:Measure X){p q u:ℝ}(hp:1<p)(hq:1<q)(hu:0<u)(hu1:u<1)
    (hEq:1/q=u+(1-u)/p)
    (f:X→ℝ≥0∞)(hf:Measurable f)
    {Eprev c Ciso:ℝ≥0∞}(hc:c≤1)
    (hIn:actualPositiveEnergy νin q f≤Eprev)
    (iso:W×(ℝ×E)→ℝ≥0∞)(hIso:Measurable iso)
    (hIsoN:actualPositiveNorm (μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))) q iso
      ≤Ciso*Eprev^(1/q:ℝ))
    (R:I→Measure ((W×(ℝ×E))×X))(A:I→W×(ℝ×E)→ℝ≥0∞)
    (hA:∀i,Measurable (A i))
    (hAF:∀i,∀ᵐy∂μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E)),A i y≠⊤)
    (hRow:∀i,(R i).fst≤(μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))).withDensity (A i))
    (B1 Bp:I→ℝ≥0∞)
    (hL1:∀i,((R i).withDensity (fun z=>f z.2^q)) univ≤B1 i*actualPositiveEnergy νin q f)
    (hLp:∀i,∃v:W×(ℝ×E)→ℝ≥0∞,Measurable v∧
      Measure.map Prod.fst ((R i).withDensity (fun z=>f z.2^(q/p)))=
        (μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))).withDensity v∧
      actualPositiveEnergy (μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))) p v≤
        (Bp i)^p*actualPositiveEnergy νin q f)
    (hDom:μ⊗ₘκ≤(μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))).withDensity iso+
      Measure.sum (fun i=>Measure.map Prod.fst ((R i).withDensity (f∘Prod.snd))))
    (hBudget:Ciso+(∑i,(B1 i)^u*(Bp i)^(1-u))≤c):
    (∀ᵐw∂μ,κ.fst w≪(volume:Measure ℝ))∧
      (∫⁻w,actualGroupTimeEnergy κ w q∂μ)≤c*Eprev:=by
  classical
  let ν:=μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))
  let P:=μ⊗ₘκ
  letI:SigmaFinite ν:=by unfold ν;infer_instance
  letI:IsFiniteMeasure P:=by unfold P;infer_instance
  let C (i:I):ℝ≥0∞:=(B1 i)^u*(Bp i)^(1-u)
  have hq0:0<q:=zero_lt_one.trans hq
  have hq1:1≤q:=hq.le
  have hEvery (i:I):∃g:W×(ℝ×E)→ℝ≥0∞,Measurable g∧
      Measure.map Prod.fst ((R i).withDensity (f∘Prod.snd))=ν.withDensity g∧
      actualPositiveNorm ν q g≤C i*Eprev^(1/q:ℝ):=by
    obtain ⟨g,hg,he,hN⟩:=actual_joint_transport_interpolation (R i) ν νin
      (hA i) (hAF i) (hRow i) hp hq hu hu1 hEq hf (hL1 i) (hLp i)
    refine ⟨g,hg,he,hN.trans ?_⟩
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hIn (one_div_nonneg.mpr hq0.le)) _
  choose g hg hgEq hgN using hEvery
  let G:=∑i,g i
  have hG:Measurable G:=by
    unfold G
    simpa only [←Finset.sum_apply] using (Finset.measurable_sum Finset.univ (fun i _=>hg i))
  have hAll:P≤ν.withDensity (iso+G):=by
    change P≤ν.withDensity iso+Measure.sum (fun i=>Measure.map Prod.fst ((R i).withDensity (f∘Prod.snd))) at hDom
    simp_rw [hgEq] at hDom
    rw [actual_finite_sum_density ν g hg] at hDom
    exact hDom.trans_eq (withDensity_add_left hIso _).symm
  obtain ⟨h,hh,hH,hNorm⟩:=actualPositiveNorm_of_domination ν P (iso+G) (hIso.add hG) hAll hq0
  have hUnique:=actualLabeledHit_density_unique μ κ h hh hH
  have hSum:actualPositiveNorm ν q h≤c*Eprev^(1/q:ℝ):=by
    calc
      _≤actualPositiveNorm ν q (iso+G):=hNorm
      _≤actualPositiveNorm ν q iso+actualPositiveNorm ν q G:=actualPositiveNorm_add ν hq1 hIso hG
      _≤actualPositiveNorm ν q iso+∑i,actualPositiveNorm ν q (g i):=
        add_le_add le_rfl (actualPositiveNorm_finset_sum ν hq1 Finset.univ g hg)
      _≤Ciso*Eprev^(1/q:ℝ)+∑i,C i*Eprev^(1/q:ℝ):=
        add_le_add hIsoN (Finset.sum_le_sum (fun i _=>hgN i))
      _=(Ciso+∑i,C i)*Eprev^(1/q:ℝ):=by rw [←Finset.sum_mul,←add_mul]
      _≤c*Eprev^(1/q:ℝ):=mul_le_mul_left hBudget _
  refine ⟨hUnique.1,?_⟩
  have hEnergy:actualPositiveEnergy ν q (actualLabelTimeDensity κ)=actualPositiveEnergy ν q h:=
    lintegral_congr_ae (hUnique.2.mono (fun z hz=>congrArg (fun a:ℝ≥0∞=>a^q) hz))
  rw [actualGroupTimeEnergy_global_eq,hEnergy]
  exact actualPositiveEnergy_contract hq1 hc hSum

/-- Iterate a verified stage contraction while propagating the
actual conditional-AC condition needed for the next stage.
The input is the stage law proved elsewhere, not a replacement
for the physical argument. -/
theorem actual_positive_stage_induction (A:ℕ→Prop)(E:ℕ→ℝ≥0∞){c:ℝ≥0∞}
    (hc:c≤1)(hA:A 0)(h0:E 0≠⊤)
    (hStep:∀n,A n→E n≠⊤→A (n+1)∧E (n+1)≤c*E n):
    ∀n,A n∧E n≠⊤∧E n≤c^n*E 0:=by
  intro n
  induction n with
  | zero => exact ⟨hA,h0,by simp⟩
  | succ n ih =>
      obtain ⟨hAn,hEn,hBound⟩:=ih
      obtain ⟨hNext,hNextBound⟩:=hStep n hAn hEn
      have hcF:c≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top hc
      have hFin:E (n+1)≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top hcF hEn) hNextBound
      refine ⟨hNext,hFin,?_⟩
      apply hNextBound.trans
      calc
        c*E n≤c*(c^n*E 0):=mul_le_mul_right hBound _
        _=c^(n+1)*E 0:=by rw [pow_succ];ac_rfl

end Caloric.Actual
