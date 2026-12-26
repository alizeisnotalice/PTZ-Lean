import R256.ActualLocalConditional

/-! The full F0 exhaustion of the actual critical Orlicz weighted
receiver. Weights can fail global integrability; the terminal input
only needs actual Lp(w). The locally defined conditional process
agrees on every gate and is adapted. The unweighted weak theorem
remains the sole analytic variation premise. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_hilbert_integrable_of_weightMoment (μ : Measure Ω) (σ w : Ω→ℝ≥0)
    (hσ : Measurable σ) (hw : Measurable w) (hσp : ∀ x,0<σ x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ)
    {p:ℝ} (hp : 1<p) (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (f : Ω→H) (hfm : Measurable f)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    Integrable f μ := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    have H := isFiniteMeasure_withDensity_ofReal hσi.2
    simpa [ENNReal.ofReal_coe_nnreal] using H.measure_univ_lt_top.ne)
  let F := fun x=>‖f x‖/(σ x:ℝ)
  have hFm : Measurable F := hfm.norm.div hσ.coe_nnreal_real
  have hFn (x:Ω) : 0≤F x := div_nonneg (norm_nonneg _) (σ x).coe_nonneg
  have hmom := actual_relative_weight_moment μ σ w hσ hw hσp hdual (fun x=>‖f x‖) hfm.norm (fun _=>norm_nonneg _)
  have hFi := actual_nonneg_integrable_of_moment ν F hFm hFn hp (hmom.trans_ne hfLp)
  have hgi : Integrable (fun x=>(σ x:ℝ)*F x) μ := (integrable_withDensity_iff_integrable_smul hσ).mp hFi
  have he : (fun x=>(σ x:ℝ)*F x)=fun x=>‖f x‖ := funext (fun x=>mul_div_cancel₀ _ (by exact_mod_cast (hσp x).ne'))
  rw [he] at hgi
  exact (integrable_norm_iff hfm.aestronglyMeasurable).1 hgi

/-- Arbitrary positive finite-valued dual weights, without global
integrability assumptions; actual Lp(w) input, actual original-filtration
localized conditional martingale. The original weak theorem on finite
measure spaces is the only remaining variation estimate premise. -/
theorem actual_weightedCritical_generalWeights (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) {C K p Q : ℝ}
    (hC : 0≤C) (hK : 1≤K) (hKC : 4*(C+1)≤K) (hp : 1<p) (hQ : 0≤Q)
    (hweak : ∀ (ν : Measure Ω),IsFiniteMeasure ν→∀ g : Ω→H,Integrable g ν→∀ v>0,
      ν {x | ENNReal.ofReal v<variationLux orliczPsi (fun n=>ν[g|filt n] x)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂ν)/v))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x))^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let A := actualWeightGate μ filt σ w
  let v := fun x=>(variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x))^p
  let B := ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂η)^(1/p)
  have hp0 : 0<p := by linarith
  have hA0 (N:ℕ) : MeasurableSet[filt 0] (A N) := actualWeightGate_measurable μ filt σ w N
  have hA (N:ℕ) : MeasurableSet (A N) := (filt.le 0) _ (hA0 N)
  have hcover : ∀ᵐ x ∂η,x∈⋃ N:ℕ,A N := (withDensity_absolutelyContinuous μ _).ae_le
    ((actualWeightGate_ae_cover μ filt σ w hσ hw hσp hwp hp hdual hAp).mono (fun x hx=>mem_iUnion.mpr hx))
  have hstage (N:ℕ) : (∫⁻ x in A N,v x ∂η)≤B^p := by
    let ν := μ.restrict (A N)
    let ξ := ν.withDensity (fun x=>(w x:ℝ≥0∞))
    have hξ : η.restrict (A N)=ξ := restrict_withDensity (hA N) _
    have hσi : Integrable (fun x=>(σ x:ℝ)) ν := actual_integrable_weight_on_gate μ (filt.le 0) (A N) (hA0 N)
      σ hσ N (fun x hx=>hx.1)
    have hwi : Integrable (fun x=>(w x:ℝ)) ν := actual_integrable_weight_on_gate μ (filt.le 0) (A N) (hA0 N)
      w hw N (fun x hx=>hx.2)
    have hfMom : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂ξ)≤∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂η := by
      rw [←hξ]
      exact setLIntegral_le_lintegral _ _
    have hfMom' : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂ξ)≠⊤ :=
      ne_of_lt (hfMom.trans_lt (lt_top_iff_ne_top.mpr hfLp))
    have hfI := actual_hilbert_integrable_of_weightMoment ν σ w hσ hw hσp hσi hp hdual f hfm hfMom'
    have hAp' := (actual_Ap_restrict_le μ filt (A N) (hA0 N) (fun x=>(w x:ℝ≥0∞)) hw.coe_nnreal_ennreal p).trans hAp
    have hupper := actual_weightedCritical_all_horizons ν filt hC hK hKC hp hQ (hweak ν inferInstance)
      σ w hσ hw hσp hwp hσi hwi hdual hAp' f hfm hfI hfMom'
    have hce (t:ℕ) := actualLocalCondExp_agrees_gate μ filt σ w f N t hfI
    have hce' : ∀ᵐ x ∂ξ,∀ t,actualLocalCondExp μ filt σ w f t x=ν[f|filt t] x :=
      (withDensity_absolutelyContinuous ν _).ae_le (ae_all_iff.mpr hce)
    have hvar : (∫⁻ x in A N,v x ∂η)=
        ∫⁻ x,(variationLux orliczPsi (fun t=>ν[f|filt t] x))^p ∂ξ := by
      change (∫⁻ x,v x ∂η.restrict (A N))=_
      rw [hξ]
      apply lintegral_congr_ae
      filter_upwards [hce'] with x hx
      change (variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x))^p=_
      rw [funext hx]
    rw [hvar]
    have H := hupper.trans (mul_le_mul_left' (ENNReal.rpow_le_rpow hfMom (by positivity : 0≤1/p))
      (ENNReal.ofReal (2*K+1)*actualSparseFactor p Q))
    have H' := ENNReal.rpow_le_rpow H hp0.le
    rwa [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one] at H'
  have hI : (∫⁻ x,v x ∂η)≤B^p := by
    nth_rewrite 1 [←Measure.restrict_eq_self_of_ae_mem hcover]
    rw [setLIntegral_iUnion_of_directed v (actualWeightGate_mono μ filt σ w).directed_le]
    exact iSup_le hstage
  have H := ENNReal.rpow_le_rpow hI (by positivity : 0≤1/p)
  rwa [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H

theorem actual_weightedR_generalWeights (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) {C K p Q r : ℝ}
    (hr : 2<r) (hC : 0≤C) (hK : 1≤K) (hKC : 4*(C+1)≤K) (hp : 1<p) (hQ : 0≤Q)
    (hweak : ∀ (ν : Measure Ω),IsFiniteMeasure ν→∀ g : Ω→H,Integrable g ν→∀ v>0,
      ν {x | ENNReal.ofReal v<variationLux orliczPsi (fun n=>ν[g|filt n] x)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂ν)/v))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationR r (fun t=>actualLocalCondExp μ filt σ w f t x))^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (allGrowthC*growthA r)*(ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)) := by
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let V := fun x=>variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x)
  let R := fun x=>variationR r (fun t=>actualLocalCondExp μ filt σ w f t x)
  let c := ENNReal.ofReal (allGrowthC*growthA r)
  have hp0 : 0<p := by linarith
  have hpoint (x:Ω) : R x≤c*V x := by
    have H := actual_endpoint_controls_all_variation r hr (fun t=>actualLocalCondExp μ filt σ w f t x)
    simpa only [psiAlpha_one_eq] using H
  have hVm : Measurable V := by
    change Measurable (fun x=>variationLux orliczPsi (fun t=>actualLocalCondExp μ filt σ w f t x))
    rw [←psiAlpha_one_eq]
    exact measurable_variationLux_PsiAlpha (α:=1) (by norm_num) _ (fun t=>(actualLocalCondExp_measurable μ filt σ w f t).mono (filt.le t) le_rfl)
  have hI : (∫⁻ x,R x^p ∂η)≤c^p*(∫⁻ x,V x^p ∂η) := by
    rw [←lintegral_const_mul (f:=fun x=>V x^p) _ (hVm.pow_const p)]
    apply lintegral_mono
    intro x
    have H := ENNReal.rpow_le_rpow (hpoint x) hp0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at H
  have H := ENNReal.rpow_le_rpow hI (by positivity : 0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  apply H.trans
  exact mul_le_mul_left' (actual_weightedCritical_generalWeights μ filt hC hK hKC hp hQ hweak σ w hσ hw
    hσp hwp hdual hAp f hfm hfLp) c

end
end R256.Actual
