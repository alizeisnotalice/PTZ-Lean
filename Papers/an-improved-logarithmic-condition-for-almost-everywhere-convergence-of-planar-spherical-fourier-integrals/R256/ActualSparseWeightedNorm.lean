import R256.ActualPositiveDuality

/-! Actual W6 positive operator norm for p≥2, on bounded relative
input F (the genuine input is Sigma*F). No boundedness of the sparse
output is presumed. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_sigma_negative_power_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hσp : ∀ x,0<σ x)
    (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    {p : ℝ} (hp : 2≤p) (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p)) :
    Integrable (fun x=>(σ x:ℝ)^(2-p)) μ := by
  apply ((integrable_const (1:ℝ)).add hwi).mono'
    ((hσ.coe_nnreal_real.pow_const _).aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (σ x).coe_nonneg _)]
  change (σ x:ℝ)^(2-p)≤1+(w x:ℝ)
  by_cases H : 1≤(σ x:ℝ)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos H (by linarith)).trans (le_add_of_nonneg_right (w x).coe_nonneg)
  · rw [hdual]
    exact (Real.rpow_le_rpow_of_exponent_ge (by exact_mod_cast hσp x) (le_of_not_ge H) (by linarith)).trans
      (le_add_of_nonneg_left (by norm_num))

theorem actualSparseAveraging_measurable {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω)
    (hA : ∀ j,MeasurableSet[filt (n j)] (A j)) (f : Ω→ℝ) :
    Measurable (actualSparseAveraging μ filt n A f) := by
  unfold actualSparseAveraging
  exact Finset.measurable_sum _ (fun j _=>(stronglyMeasurable_condExp.mono (filt.le (n j))).measurable.indicator
      (filt.le (n j) _ (hA j)))

theorem actualSparseAveraging_nonneg_ae {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω)
    (f : Ω→ℝ) (hn : ∀ x,0≤f x) : 0≤ᵐ[μ] actualSparseAveraging μ filt n A f := by
  have H (j:ι) : ∀ᵐ x ∂μ,0≤μ[f|filt (n j)] x := condExp_nonneg (Eventually.of_forall hn)
  filter_upwards [ae_all_iff.mpr H] with x hx
  change 0≤actualSparseAveraging μ filt n A f x
  unfold actualSparseAveraging
  apply Finset.sum_nonneg
  intro j _
  by_cases h : x∈A j <;> simp [h,hx j]

theorem actual_nonneg_weighted_pair (μ : Measure Ω) (w : Ω→ℝ≥0) (hw : Measurable w)
    (S G : Ω→ℝ) (hSm : Measurable S) (hGm : Measurable G) (hGn : ∀ x,0≤G x) :
    (∫⁻ x,ENNReal.ofReal (max 0 (S x)*G x) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))=
      ∫⁻ x,ENNReal.ofReal (S x*((w x:ℝ)*G x)) ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>(w x:ℝ≥0∞))
    (g:=fun x=>ENNReal.ofReal (max 0 (S x)*G x)) hw.coe_nnreal_ennreal
    (ENNReal.measurable_ofReal.comp ((measurable_const.max hSm).mul hGm))]
  apply lintegral_congr
  intro x
  change (w x:ℝ≥0∞)*ENNReal.ofReal (max 0 (S x)*G x)=_
  rw [←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul (w x).coe_nonneg]
  by_cases H : 0≤S x
  · rw [max_eq_right H]; congr 1; ring
  · rw [max_eq_left (le_of_not_ge H),zero_mul,mul_zero,ENNReal.ofReal_zero,eq_comm,ENNReal.ofReal_eq_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge H) (mul_nonneg (w x).coe_nonneg (hGn x))

/-- All actual p≥2 finite sparse masks: the output of the positive
averaging operator, truncated only on its exceptional null set, has
the A_p-linear bound, with bounded nonnegative relative input. -/
theorem actual_sparse_weighted_norm_pge2_bounded {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (N : ℕ) (n : ι→ℕ) (hn : ∀ j,n j≤N)
    (A E : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (hE : ∀ j,MeasurableSet (E j)) (hEA : ∀ j,E j⊆A j)
    (hd : Pairwise (Function.onFun Disjoint E))
    (hbudget : ∀ j,∀ D : Set Ω,MeasurableSet[filt (n j)] D→(1/2:ℝ≥0∞)*μ (D∩A j)≤μ (D∩E j))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    [IsFiniteMeasure (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))]
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    {p Q T : ℝ} (hp : 2≤p) (hQ : 0≤Q) (hT : 0≤T)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : ∀ k≤N,∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x *
      (μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q)
    (F : Ω→ℝ) (hFm : Measurable F)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hFb : ∀ x,F x≤T) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x))^p)
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      ENNReal.ofReal ((2:ℝ)^(p-1)*Q)*
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p)
        ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞))))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor (p/(p-1))))^(1/(p/(p-1))) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let f := fun x=>(σ x:ℝ)*F x
  let S := actualSparseAveraging μ filt n A f
  let r := p/(p-1)
  have hp1 : 1<p := by linarith
  have hpq : p.HolderConjugate r := Real.HolderConjugate.conjExponent hp1
  have hr0 := hpq.symm.pos
  have hpow := actual_sigma_negative_power_integrable μ σ w hσ hσp hwi hp hdual
  let C := ENNReal.ofReal ((2:ℝ)^(p-1)*Q)*
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p) ∂ν))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor r))^(1/r)
  have hSm := actualSparseAveraging_measurable μ filt n A hA f
  change (∫⁻ x,ENNReal.ofReal ((max 0 (S x))^p) ∂η)^(1/p)≤C
  apply actual_positive_Lp_from_pairing η (fun x=>max 0 (S x))
    (measurable_const.max hSm) (fun x=>le_max_left _ _) hpq C
  intro G hGm hGn hGb
  obtain ⟨T',hGb'⟩ := hGb
  let T'' := max T (max 0 T')
  have hT'' : 0≤T'' := (le_max_left _ _).trans (le_max_right _ _)
  have hGbound (x:Ω) : G x≤T'' := (hGb' x).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hFbound (x:Ω) : F x≤T'' := (hFb x).trans (le_max_left _ _)
  have hGi : Integrable G η := (integrable_const T'').mono' hGm.aestronglyMeasurable
    (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (hGn x)];exact hGbound x))
  rw [actual_nonneg_weighted_pair μ w hw S G hSm hGm hGn]
  have H := actual_sparse_weighted_family_pge2 μ filt N n hn A E hA hE hEA hd hbudget σ w hσ hw
    hσp hwp hσi hwi hp hQ hT'' hpow hdual hAp F G hFm hGm hF hGi hFn hGn hFbound hGbound
  apply H.trans
  change ENNReal.ofReal ((2:ℝ)^(p-1)*Q)*
    ((ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p) ∂ν))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor r)*(∫⁻ x,ENNReal.ofReal (G x^r) ∂η))^(1/r))≤
    C*(∫⁻ x,ENNReal.ofReal (G x^r) ∂η)^(1/r)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/r)]
  dsimp [C]
  rw [←mul_assoc,←mul_assoc]

end
end R256.Actual
