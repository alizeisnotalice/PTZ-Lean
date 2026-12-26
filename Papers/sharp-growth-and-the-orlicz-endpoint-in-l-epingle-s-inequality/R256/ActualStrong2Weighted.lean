import R256.ActualWeightedExhausted
import R256.ActualGundyWeak

/-! All genuine discrete weighted consequences from the sole critical
strong L² estimate. No additional weak-(1,1) hypothesis. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_weightedCritical_generalWeights_from_strong2 (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) {D p Q : ℝ}
    (hD : 0≤D) (hp : 1<p) (hQ : 0≤Q)
    (hL2 : ∀ (ν : Measure Ω), IsFiniteMeasure ν→∀ g : Ω→H, Integrable g ν→
      Integrable (fun x=>‖g x‖^2) ν→
      (∫⁻ x,(variationLux orliczPsi (fun n=>ν[g|filt n] x))^(2:ℕ) ∂ν)≤
        ENNReal.ofReal (D*(∫ x,‖g x‖^2 ∂ν)))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x))^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (2*(4*(5+24*D+1))+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  apply actual_weightedCritical_generalWeights μ filt (C:=5+24*D) (K:=4*(5+24*D+1)) (by positivity) (by linarith) le_rfl hp hQ ?_ σ w hσ hw hσp hwp hdual hAp f hfm hfLp
  intro ν hν g hg v hv
  letI : IsFiniteMeasure ν := hν
  exact actual_gundy_weak_all ν filt hD (hL2 ν hν) g hg hv

theorem actual_weightedR_generalWeights_from_strong2 (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) {D p Q r : ℝ}
    (hr : 2<r) (hD : 0≤D) (hp : 1<p) (hQ : 0≤Q)
    (hL2 : ∀ (ν : Measure Ω), IsFiniteMeasure ν→∀ g : Ω→H, Integrable g ν→
      Integrable (fun x=>‖g x‖^2) ν→
      (∫⁻ x,(variationLux orliczPsi (fun n=>ν[g|filt n] x))^(2:ℕ) ∂ν)≤
        ENNReal.ofReal (D*(∫ x,‖g x‖^2 ∂ν)))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationR r (fun t=>actualLocalCondExp μ filt σ w f t x))^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (allGrowthC*growthA r)*(ENNReal.ofReal (2*(4*(5+24*D+1))+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)) := by
  apply actual_weightedR_generalWeights μ filt hr (C:=5+24*D) (K:=4*(5+24*D+1)) (by positivity) (by linarith) le_rfl hp hQ ?_ σ w hσ hw hσp hwp hdual hAp f hfm hfLp
  intro ν hν g hg v hv
  letI : IsFiniteMeasure ν := hν
  exact actual_gundy_weak_all ν filt hD (hL2 ν hν) g hg hv

end
end R256.Actual
