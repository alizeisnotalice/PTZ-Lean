import R256.ActualCriticalStrong2
import R256.ActualStrong2Weighted

/-! Actual arbitrary-filtration unweighted critical strong L² and
unconditional weak and weighted consequences on all discrete horizons.
No stochastic estimate remains as a premise. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {Ω:Type*} [m0:MeasurableSpace Ω]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_critical_strong2_all (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) (f:Ω→H) (hf:Integrable f μ)
    (hf2:Integrable (fun x=>‖f x‖^2) μ) :
    (∫⁻ x,(variationLux orliczPsi (fun k=>μ[f|filt k] x))^(2:ℕ) ∂μ)≤
      ENNReal.ofReal (binaryCriticalD*(∫ x,‖f x‖^2 ∂μ)) := by
  let M := fun k=>μ[f|filt k]
  let U := fun N x=>discreteIntervalLux orliczPsi (fun k=>M k x) 0 N
  have hfLp:MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf.1).mpr hf2
  have hM (k:ℕ) : Measurable (M k) := (stronglyMeasurable_condExp.mono (filt.le k)).measurable
  have hMLp (k:ℕ) (hk:k≤k) : MemLp (M k) 2 μ := hfLp.condExp
  have hUm (N:ℕ) : Measurable (U N) := (discreteIntervalLux_measurable_at filt (fun n=>μ[f|filt n])
    (fun _=>stronglyMeasurable_condExp.measurable) (a:=0) (b:=N) (r:=N) le_rfl).mono (filt.le N) le_rfl
  have hmono : Monotone (fun N x=>(U N x)^2) := by
    intro n m hnm x
    exact pow_le_pow_left' (discreteIntervalLux_mono _ _ (fun k hk=>⟨hk.1,hk.2.trans hnm⟩)) 2
  have hI (N:ℕ) : (∫⁻ x,U N x^2 ∂μ)≤ENNReal.ofReal (binaryCriticalD*∫ x,‖f x‖^2 ∂μ) := by
    let W:=fun x=>finiteLuxReal (fun k=>M k x) N
    have hW := finiteLuxReal_memLp μ M N hM (fun k _=>hMLp k le_rfl)
    have hI2 := (memLp_two_iff_integrable_sq hW.1).mp hW
    have he : (∫⁻ x,U N x^2 ∂μ)=ENNReal.ofReal (∫ x,W x^2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI2 (Eventually.of_forall (fun _=>sq_nonneg _))]
      apply lintegral_congr
      intro x
      change (U N x)^2=ENNReal.ofReal ((U N x).toReal^2)
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (finiteLux_ne_top _ N)]
    rw [he]
    exact ENNReal.ofReal_le_ofReal (actual_critical_strong2_finite_real μ filt f hfLp N)
  have hEq (x:Ω) : (variationLux orliczPsi (fun k=>M k x))^(2:ℕ)=⨆ N,(U N x)^2 := by
    rw [actual_variationLux_eq_iSup_interval]
    have H:=actual_ennreal_rpow_iSup_pos (fun N=>U N x) (by norm_num : 0<(2:ℝ))
    simpa only [ENNReal.rpow_two,U] using H
  change (∫⁻ x,(variationLux orliczPsi (fun k=>M k x))^(2:ℕ) ∂μ)≤_
  simp_rw [hEq]
  rw [lintegral_iSup (f:=fun N x=>U N x^2) (fun N=>(hUm N).pow_const (2:ℕ)) hmono]
  exact iSup_le hI

def actualCriticalWeakC : ℝ := 5+24*binaryCriticalD

theorem actual_critical_weak (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) {s:ℝ} (hs:0<s) :
    μ {x|ENNReal.ofReal s<variationLux orliczPsi (fun k=>μ[f|filt k] x)}≤
      ENNReal.ofReal (actualCriticalWeakC*(∫ x,‖f x‖ ∂μ)/s) :=
  actual_gundy_weak_all μ filt binaryCriticalD_nonneg
    (fun g hg hg2=>actual_critical_strong2_all μ filt g hg hg2) f hf hs

theorem actual_r_weak (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) {r s:ℝ} (hr:2<r) (hs:0<s) :
    μ {x|ENNReal.ofReal s<variationR r (fun k=>μ[f|filt k] x)}≤
      ENNReal.ofReal (actualCriticalWeakC*allGrowthC*growthA r*(∫ x,‖f x‖ ∂μ)/s) := by
  let c:=allGrowthC*growthA r
  have hC : 0<allGrowthC := by
    unfold allGrowthC
    exact mul_pos endpointGrowthC_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hc : 0<c := mul_pos hC (growthA_pos hr)
  have hsub : {x|ENNReal.ofReal s<variationR r (fun k=>μ[f|filt k] x)}⊆
      {x|ENNReal.ofReal (s/c)<variationLux orliczPsi (fun k=>μ[f|filt k] x)} := by
    intro x hx
    have H := actual_endpoint_controls_all_variation r hr (fun k=>μ[f|filt k] x)
    rw [psiAlpha_one_eq] at H
    change ENNReal.ofReal (s/c)<variationLux _ _
    by_contra! hn
    have H' := H.trans (mul_le_mul_left' hn (ENNReal.ofReal c))
    change variationR r (fun k=>μ[f|filt k] x)≤ENNReal.ofReal c*ENNReal.ofReal (s/c) at H'
    rw [←ENNReal.ofReal_mul hc.le, show c*(s/c)=s by field_simp [hc.ne']] at H'
    exact (not_lt_of_ge H') hx
  apply (measure_mono hsub).trans
  have H := actual_critical_weak μ filt f hf (s:=s/c) (by positivity)
  convert H using 2
  dsimp [c]
  field_simp [hs.ne',hC.ne',(growthA_pos hr).ne'] <;> ring

def actualCriticalStrongFactor (p Q:ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2*(4*(actualCriticalWeakC+1))+1)*actualSparseFactor p Q

theorem actual_weighted_critical_integrable (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p Q:ℝ} (hp:1<p) (hQ:0≤Q)
    (σ w:Ω→ℝ≥0) (hσ:Measurable σ) (hw:Measurable w)
    (hσp:∀ x,0<σ x) (hwp:∀ x,0<w x)
    (hdual:∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp:actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationLux orliczPsi (fun k=>μ[f|filt k] x))^p
      ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤actualCriticalStrongFactor p Q*
      (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  let g:=hf.1.mk f
  have hfg : f=ᵐ[μ] g := hf.1.ae_eq_mk
  have hg : Integrable g μ := (integrable_congr hfg).mp hf
  have hgmeas : Measurable g := hf.1.measurable_mk
  let η:=μ.withDensity (fun x=>(w x:ℝ≥0∞))
  have hfgη : f=ᵐ[η] g := (withDensity_absolutelyContinuous μ _).ae_le hfg
  have hI : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂η)=(∫⁻ x,ENNReal.ofReal (‖g x‖^p) ∂η) :=
    lintegral_congr_ae (hfgη.mono (fun x h=>by change ENNReal.ofReal (‖f x‖^p)=ENNReal.ofReal (‖g x‖^p); rw [h]))
  have H := actual_weightedCritical_generalWeights_from_strong2 μ filt binaryCriticalD_nonneg hp hQ
    (fun ν hν g hg hg2=>by letI:IsFiniteMeasure ν:=hν; exact actual_critical_strong2_all ν filt g hg hg2)
    σ w hσ hw hσp hwp hdual hAp g hgmeas (by rwa [←hI])
  have hcover := actualWeightGate_ae_cover μ filt σ w hσ hw hσp hwp hp hdual hAp
  have hce (k:ℕ) : actualLocalCondExp μ filt σ w g k=ᵐ[μ] μ[f|filt k] :=
    (actualLocalCondExp_agrees_global μ filt σ w g hg k hcover).trans (condExp_congr_ae hfg.symm)
  have hceη : ∀ᵐ x ∂η,∀ k,actualLocalCondExp μ filt σ w g k x=μ[f|filt k] x :=
    (withDensity_absolutelyContinuous μ _).ae_le (ae_all_iff.mpr hce)
  have hV : (∫⁻ x,(variationLux orliczPsi (fun k=>actualLocalCondExp μ filt σ w g k x))^p ∂η)=
      ∫⁻ x,(variationLux orliczPsi (fun k=>μ[f|filt k] x))^p ∂η := by
    apply lintegral_congr_ae
    filter_upwards [hceη] with x hx
    rw [funext hx]
  change (∫⁻ x,(variationLux orliczPsi (fun k=>actualLocalCondExp μ filt σ w g k x))^p ∂η)^(1/p)≤
     actualCriticalStrongFactor p Q*(∫⁻ x,ENNReal.ofReal (‖g x‖^p) ∂η)^(1/p) at H
  rwa [hV,←hI] at H

theorem actual_weighted_r_integrable (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p Q r:ℝ} (hr:2<r) (hp:1<p) (hQ:0≤Q)
    (σ w:Ω→ℝ≥0) (hσ:Measurable σ) (hw:Measurable w)
    (hσp:∀ x,0<σ x) (hwp:∀ x,0<w x)
    (hdual:∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp:actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationR r (fun k=>μ[f|filt k] x))^p
      ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤ENNReal.ofReal (allGrowthC*growthA r)*
        (actualCriticalStrongFactor p Q*(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)) := by
  let η:=μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let R:=fun x=>variationR r (fun k=>μ[f|filt k] x)
  let V:=fun x=>variationLux orliczPsi (fun k=>μ[f|filt k] x)
  let c:=ENNReal.ofReal (allGrowthC*growthA r)
  have hp0:0<p := by linarith
  have hpoint (x:Ω) : R x≤c*V x := by
    have H:=actual_endpoint_controls_all_variation r hr (fun k=>μ[f|filt k] x)
    simpa only [psiAlpha_one_eq] using H
  have hVm:Measurable V := by
    dsimp [V]
    rw [←psiAlpha_one_eq]
    exact measurable_variationLux_PsiAlpha (α:=1) (by norm_num) _ (fun k=>(stronglyMeasurable_condExp.mono (filt.le k)).measurable)
  have hI : (∫⁻ x,R x^p ∂η)≤c^p*(∫⁻ x,V x^p ∂η) := by
    rw [←lintegral_const_mul (f:=fun x=>V x^p) _ (hVm.pow_const p)]
    exact lintegral_mono (fun x=>by have H:=ENNReal.rpow_le_rpow (hpoint x) hp0.le; rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at H)
  have H := ENNReal.rpow_le_rpow hI (by positivity : 0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  exact H.trans (mul_le_mul_left' (actual_weighted_critical_integrable μ filt hp hQ σ w hσ hw hσp hwp hdual hAp f hf hfLp) c)

end
end R256.Actual
