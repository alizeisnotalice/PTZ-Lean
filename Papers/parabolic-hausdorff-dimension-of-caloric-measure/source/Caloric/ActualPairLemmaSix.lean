import Caloric.ActualPairSplit

/-! Literal original Lemma 6: all independent nonnegative Borel
incoming time densities at the two representatives, with conditional
actual output densities, q=1+θ. The exact strict entropy certificate,
true stationary contact law, conditional Jensen and midpoint
reflection are all discharged by imported proofs. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real

def literalPairGain (θ:ℝ):ℝ := 205/1000-(θ/2)*(1024+6*27)

def literalPairFactor (θ:ℝ):ℝ := 1-literalPairGain θ*θ/(27*(1+θ))

lemma literalPairMoment_nonneg {θ:ℝ} (hθ0:0≤θ) (hθ1:θ≤1/4) :
    0≤1-literalPairGain θ*θ/27 := by
  unfold literalPairGain
  have hp:0≤θ/2*(1024+6*27):=by positivity
  have h := mul_le_mul_of_nonneg_right (show (205/1000:ℝ)-θ/2*(1024+6*27)≤205/1000 by linarith) hθ0
  nlinarith

lemma literalPairFactor_root {θ:ℝ} (hθ0:0≤θ) (hθ1:θ≤1/4) :
    (1-literalPairGain θ*θ/27)^(1/(1+θ):ℝ)≤literalPairFactor θ := by
  have hQ:0<1+θ:=by linarith
  have h1 : -1≤ -(literalPairGain θ*θ/27) := by linarith [literalPairMoment_nonneg hθ0 hθ1]
  have h2 : 0≤1/(1+θ):=by positivity
  have h3 : 1/(1+θ)≤1 := (div_le_one₀ hQ).2 (by linarith)
  have h := rpow_one_add_le_one_add_mul_self h1 h2 h3
  rw [show 1+ -(literalPairGain θ*θ/27)=1-literalPairGain θ*θ/27 by ring] at h
  unfold literalPairFactor
  convert h using 1 <;> field_simp [hQ.ne'] <;> ring

/-- Integrated true split density gives the exact coefficient from
mean mass and signed entropy. This is the original (not conditional)
energy estimate before taking the q-th root. -/
theorem actual_pair_split_energy {θ:ℝ}(hθ0:0<θ)(hθ1:θ≤1/4)
    {f g:ℝ→ℝ≥0∞}(hf:Measurable f)(hg:Measurable g):
    (∫⁻y,(pairSplitAction false f g y)^(1+θ)+(pairSplitAction true f g y)^(1+θ)∂pairOutputReference)≤
      ENNReal.ofReal (1-literalPairGain θ*θ/27)*(∫⁻s,(f s+g s)^(1+θ)) := by
  let q:=1+θ
  have hq:1<q:=by unfold q;linarith
  have hAE:=pairSplitAction_power_AE hq hf hg
  apply (lintegral_mono_ae hAE).trans
  rw [lintegral_add_left ((pairPureAction_measurable false (hf.add hg)).pow_const _)]
  have h0:=pairPure_weighted_energy false hq (hf.add hg)
  have h1:=pairPure_weighted_energy true hq (hf.add hg)
  apply (add_le_add h0 h1).trans
  rw [←mul_add,←lintegral_add_left ((pairPhaseDensity_phase_measurable 0 false).pow_const _),mul_comm]
  exact mul_le_mul' (actual_pair_stationary_power_gain hθ0.le hθ1) le_rfl

/-- Numbered Lemma 6, exact original norm and contraction factor.
The left integral is the expected sum of actual conditional outgoing
q-powers; the right is the q-norm of the independent incoming sum.
The result includes existence of both actual Borel output densities. -/
theorem literal_lemma6_pair {θ:ℝ} (hθ0:0<θ) (hθ1:θ≤1/4)
    {f g:ℝ→ℝ≥0∞} (hf:Measurable f) (hg:Measurable g) :
    ∃ T:Bool→PairOutput→ℝ≥0∞,(∀side,Measurable (T side)) ∧
      (∀side,Measure.map Prod.fst ((pairGlobalJoint false side).withDensity (f∘Prod.snd))+
        Measure.map Prod.fst ((pairGlobalJoint true side).withDensity (g∘Prod.snd))=
          pairOutputReference.withDensity (T side)) ∧
      (∫⁻w,∫⁻t,(T false (w,t))^(1+θ)+(T true (w,t))^(1+θ)∂volume∂renewalClockMeasure)^(1/(1+θ):ℝ)≤
        ENNReal.ofReal (literalPairFactor θ)*(∫⁻s,(f s+g s)^(1+θ))^(1/(1+θ):ℝ) := by
  let T (side:Bool):=pairSplitAction side f g
  have hT (side:Bool):Measurable (T side):=pairSplitAction_measurable side hf hg
  refine ⟨T,hT,fun side=>pairSplitAction_actual_density side hf hg,?_⟩
  have hM:Measurable (fun y:PairOutput=>(T false y)^(1+θ)+(T true y)^(1+θ)):=
    ((hT false).pow_const _).add ((hT true).pow_const _)
  rw [←lintegral_prod _ hM.aemeasurable]
  have hθ : 0≤1/(1+θ):=by positivity
  have hE:=ENNReal.rpow_le_rpow (actual_pair_split_energy hθ0 hθ1 hf hg) hθ
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ,ENNReal.ofReal_rpow_of_nonneg (literalPairMoment_nonneg hθ0.le hθ1) hθ] at hE
  apply hE.trans
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (literalPairFactor_root hθ0.le hθ1)) le_rfl

end Caloric.Actual
