import R256.ActualApFiniteBridge

/-! Actual W6 on physical nonnegative Lp(w) input, using the original
extended characteristic, in the finite-positive-weight case. Relative
division and genuine weighted norms are checked exactly. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_relative_weight_moment (μ : Measure Ω) (σ w : Ω→ℝ≥0)
    (hσ : Measurable σ) (hw : Measurable w) (hσp : ∀ x,0<σ x)
    {p:ℝ} (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (f : Ω→ℝ) (hfm : Measurable f) (hfn : ∀ x,0≤f x) :
    (∫⁻ x,ENNReal.ofReal ((f x/(σ x:ℝ))^p) ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞)))=
      ∫⁻ x,ENNReal.ofReal (f x^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)) := by
  rw [lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>(σ x:ℝ≥0∞))
      (g:=fun x=>ENNReal.ofReal ((f x/(σ x:ℝ))^p)) hσ.coe_nnreal_ennreal
      (ENNReal.measurable_ofReal.comp ((hfm.div hσ.coe_nnreal_real).pow_const _)),
    lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>(w x:ℝ≥0∞))
      (g:=fun x=>ENNReal.ofReal (f x^p)) hw.coe_nnreal_ennreal (ENNReal.measurable_ofReal.comp (hfm.pow_const _))]
  apply lintegral_congr
  intro x
  change (σ x:ℝ≥0∞)*ENNReal.ofReal ((f x/(σ x:ℝ))^p)=(w x:ℝ≥0∞)*ENNReal.ofReal (f x^p)
  rw [←ENNReal.ofReal_coe_nnreal (p:=σ x),←ENNReal.ofReal_coe_nnreal (p:=w x),
    ←ENNReal.ofReal_mul (σ x).coe_nonneg,←ENNReal.ofReal_mul (w x).coe_nonneg]
  congr 1
  rw [Real.div_rpow (hfn x) (σ x).coe_nonneg,hdual,
    Real.rpow_sub (by exact_mod_cast hσp x),Real.rpow_one]
  ring

theorem actual_nonneg_integrable_of_moment (ν : Measure Ω) [IsFiniteMeasure ν]
    (F : Ω→ℝ) (hFm : Measurable F) (hFn : ∀ x,0≤F x) {p : ℝ} (hp : 1<p)
    (hI : (∫⁻ x,ENNReal.ofReal (F x^p) ∂ν)≠⊤) : Integrable F ν := by
  have hP0 (x:Ω) : 0≤F x^p := Real.rpow_nonneg (hFn x) _
  have hP : Integrable (fun x=>F x^p) ν := by
    refine ⟨(hFm.pow_const _).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hP0)]
    exact lt_top_iff_ne_top.mpr hI
  apply ((integrable_const (1:ℝ)).add hP).mono' hFm.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (hFn x)]
  change F x≤1+F x^p
  by_cases H : F x≤1
  · exact H.trans (le_add_of_nonneg_right (hP0 x))
  · have H' : F x≤F x^p := by
      nth_rewrite 1 [←Real.rpow_one (F x)]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge H) hp.le
    exact H'.trans (le_add_of_nonneg_left (by norm_num))

theorem actual_sparse_weighted_norm_physical {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (N : ℕ) (n : ι→ℕ) (hn : ∀ j,n j≤N)
    (A E : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (hE : ∀ j,MeasurableSet (E j)) (hEA : ∀ j,E j⊆A j)
    (hd : Pairwise (Function.onFun Disjoint E))
    (hbudget : ∀ j,∀ D : Set Ω,MeasurableSet[filt (n j)] D→(1/2:ℝ≥0∞)*μ (D∩A j)≤μ (D∩E j))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    {p Q : ℝ} (hp : 1<p) (hQ : 0≤Q)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→ℝ) (hfm : Measurable f) (hfn : ∀ x,0≤f x)
    (hf : (∫⁻ x,ENNReal.ofReal (f x^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A f x))^p)
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      actualSparseFactor p Q*(∫⁻ x,ENNReal.ofReal (f x^p)
        ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    have H := isFiniteMeasure_withDensity_ofReal hσi.2
    simpa [ENNReal.ofReal_coe_nnreal] using H.measure_univ_lt_top.ne)
  letI : IsFiniteMeasure η := isFiniteMeasure_withDensity (by
    have H := isFiniteMeasure_withDensity_ofReal hwi.2
    simpa [ENNReal.ofReal_coe_nnreal] using H.measure_univ_lt_top.ne)
  let F := fun x=>f x/(σ x:ℝ)
  have hFm : Measurable F := hfm.div hσ.coe_nnreal_real
  have hFn (x:Ω) : 0≤F x := div_nonneg (hfn x) (σ x).coe_nonneg
  have hmom := actual_relative_weight_moment μ σ w hσ hw hσp hdual f hfm hfn
  have H0 : (∫⁻ x,ENNReal.ofReal (F x^p) ∂ν)≠⊤ := hmom.trans_ne hf
  have hFi := actual_nonneg_integrable_of_moment ν F hFm hFn hp H0
  have hAp' (k:ℕ) (_ : k≤N) := actual_Ap_finite_conditional μ filt σ w hσ hw hσp hwp hσi hwi hp hQ hdual hAp k
  have H := actual_sparse_weighted_norm_finite μ filt N n hn A E hA hE hEA hd hbudget σ w hσ hw
    hσp hwp hσi hwi hp hQ hdual hAp' F hFm hFi hFn
  have hF : (fun x=>(σ x:ℝ)*F x)=f := by
    funext x
    exact mul_div_cancel₀ _ (by exact_mod_cast (hσp x).ne')
  rwa [hF,hmom] at H

end
end R256.Actual
