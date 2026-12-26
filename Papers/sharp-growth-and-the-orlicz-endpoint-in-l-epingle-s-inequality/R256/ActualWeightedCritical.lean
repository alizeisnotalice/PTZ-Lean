import R256.ActualSparseLabels

/-! Actual finite-weight original-filtration critical Orlicz weighted
upper estimate, conditional ONLY on the whole-class actual unweighted
weak variation theorem. Every stopping label and all deterministic and
weighted sparse bounds are implemented on the actual probability space. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_weightedCritical_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    {C K p Q : ℝ} (hC : 0≤C) (hK : 1≤K) (hKC : 4*(C+1)≤K) (hp : 1<p) (hQ : 0≤Q)
    (hweak : ∀ g : Ω→H,Integrable g μ→∀ v>0,
      μ {x | ENNReal.ofReal v<variationLux orliczPsi (fun n=>μ[g|filt n] x)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/v))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f) (hf : Integrable f μ)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤)
    (N : ℕ) :
    (∫⁻ x,(discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N)^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let M := fun t=>μ[f|filt t]
  let g := fun x=>‖f x‖
  let F := fun t=>μ[g|filt t]
  let A := sparseLabelA M F K N
  let E := sparseLabelE M F K N
  let n := fun i:SparseLabel N=>i.2.val
  let S := actualSparseAveraging μ filt n A g
  have hp0 : 0<p := by linarith
  have hK0 : 0<K := (by norm_num : (0:ℝ)<1).trans_le hK
  have hM (n:ℕ) : Measurable[filt n] (M n) := stronglyMeasurable_condExp.measurable
  have hF (n:ℕ) : Measurable[filt n] (F n) := stronglyMeasurable_condExp.measurable
  have hA (i:SparseLabel N) := sparseLabelA_measurable filt M F hM hF K N i
  have hE (i:SparseLabel N) := sparseLabelE_measurable filt M F hM hF K N i
  have hlocal (s:ℕ) (_ : s≤N) (D:Set Ω) (hD : MeasurableSet[filt s] D) :
      μ (D∩{x|sparseNext (fun t=>M t x) (fun t=>F t x) K N s≤N})≤(1/2:ℝ≥0∞)*μ D := by
    apply (actual_sparse_local_weak μ filt f hf M F (fun _=>EventuallyEq.rfl) (fun _=>EventuallyEq.rfl)
        hC hK0 hweak N s D hD (hF s)).trans
    apply mul_le_mul_right'
    rw [show (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos (by norm_num : 0<(2:ℝ))]; norm_num]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hK0).2 (by linarith))
  have hbudget := sparseLabel_half_budget μ filt M F hM hF K N hlocal
  have hsparse := actual_sparse_weighted_norm_physical μ filt N n
    (fun i=>Nat.le_of_lt_succ i.2.isLt) A E hA hE (fun _=>inter_subset_left)
    (sparseLabelE_pairwiseDisjoint M F K N) hbudget σ w hσ hw hσp hwp hσi hwi hp hQ hdual hAp
    g hfm.norm (fun _=>norm_nonneg _) hfLp
  have hpoint := actual_sparseDomination_condExp μ filt f hf hK N
  have hpoint' : ∀ᵐ x ∂η,discreteIntervalLux orliczPsi (fun t=>M t x) 0 N≤
      ENNReal.ofReal (2*K+1)*ENNReal.ofReal (max 0 (S x)) := by
    have H : ∀ᵐ x ∂η,discreteIntervalLux orliczPsi (fun t=>M t x) 0 N≤ENNReal.ofReal ((2*K+1)*
        sparseNodeMass (fun t=>M t x) (fun t=>F t x) K N) :=
      (withDensity_absolutelyContinuous μ _).ae_le hpoint
    filter_upwards [H] with x hx
    rw [←actual_sparse_label_sum μ filt M g K N x] at hx
    apply hx.trans
    change ENNReal.ofReal ((2*K+1)*S x)≤_
    rw [←ENNReal.ofReal_mul (by positivity : 0≤2*K+1)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  let c := ENNReal.ofReal (2*K+1)
  have hSm := actualSparseAveraging_measurable μ filt n A hA g
  have hI : (∫⁻ x,(discreteIntervalLux orliczPsi (fun t=>M t x) 0 N)^p ∂η)≤
      c^p*(∫⁻ x,ENNReal.ofReal ((max 0 (S x))^p) ∂η) := by
    rw [←lintegral_const_mul (f:=fun x=>ENNReal.ofReal ((max 0 (S x))^p)) _
      (ENNReal.measurable_ofReal.comp ((measurable_const.max hSm).pow_const p))]
    apply lintegral_mono_ae
    filter_upwards [hpoint'] with x hx
    have H := ENNReal.rpow_le_rpow hx hp0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,ENNReal.ofReal_rpow_of_nonneg (le_max_left _ _) hp0.le] at H
  have H := ENNReal.rpow_le_rpow hI (by positivity : 0≤1/p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p),←ENNReal.rpow_mul,
      show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  apply H.trans
  change c*(∫⁻ x,ENNReal.ofReal ((max 0 (S x))^p) ∂η)^(1/p)≤_
  rw [mul_assoc]
  exact mul_le_mul_left' hsparse c

/-- The same true conditional upper theorem at every discrete time,
by the increasing all-horizon Luxemburg supremum. -/
theorem actual_weightedCritical_all_horizons {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    {C K p Q : ℝ} (hC : 0≤C) (hK : 1≤K) (hKC : 4*(C+1)≤K) (hp : 1<p) (hQ : 0≤Q)
    (hweak : ∀ g : Ω→H,Integrable g μ→∀ v>0,
      μ {x | ENNReal.ofReal v<variationLux orliczPsi (fun n=>μ[g|filt n] x)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/v))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (f : Ω→H) (hfm : Measurable f) (hf : Integrable f μ)
    (hfLp : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))≠⊤) :
    (∫⁻ x,(variationLux orliczPsi (fun t=>μ[f|filt t] x))^p
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p) := by
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let U := fun N x=>discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N
  let B := ENNReal.ofReal (2*K+1)*actualSparseFactor p Q*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂η)^(1/p)
  have hp0 : 0<p := by linarith
  have hUm (N:ℕ) : Measurable (U N) := (discreteIntervalLux_measurable_at filt (fun n=>μ[f|filt n])
    (fun _=>stronglyMeasurable_condExp.measurable) (a:=0) (b:=N) (r:=N) le_rfl).mono (filt.le N) le_rfl
  have hmono : Monotone (fun N x=>(U N x)^p) := by
    intro n m hnm x
    exact ENNReal.rpow_le_rpow (discreteIntervalLux_mono _ _ (fun t ht=>⟨ht.1,ht.2.trans hnm⟩)) hp0.le
  have hI (N:ℕ) : (∫⁻ x,U N x^p ∂η)≤B^p := by
    have H := actual_weightedCritical_finite μ filt hC hK hKC hp hQ hweak σ w hσ hw hσp hwp hσi hwi
      hdual hAp f hfm hf hfLp N
    have H' := ENNReal.rpow_le_rpow H hp0.le
    rwa [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one] at H'
  change (∫⁻ x,(variationLux orliczPsi (fun t=>μ[f|filt t] x))^p ∂η)^(1/p)≤B
  simp_rw [actual_variationLux_eq_iSup_interval,actual_ennreal_rpow_iSup_pos _ hp0]
  change (∫⁻ x,⨆ N,U N x^p ∂η)^(1/p)≤B
  rw [lintegral_iSup (f:=fun N x=>U N x^p) (fun N=>(hUm N).pow_const p) hmono]
  have H := ENNReal.rpow_le_rpow (iSup_le hI) (by positivity : 0≤1/p)
  rwa [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H

end
end R256.Actual
