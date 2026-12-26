import R256.ActualSparseMonotone

/-! Actual finite-density W6 at every 1<p<∞, arbitrary nonnegative
integrable relative input, independent of horizon/cardinality. The
bounded-input theorem is extended by actual monotone conditional
expectations and finite sparse averaging. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

def actualSparseApScale (p Q : ℝ) : ℝ :=
  if 2≤p then (2:ℝ)^(p-1)*Q else (2:ℝ)^(p/(p-1)-1)*Q^(1/(p-1))

def actualSparseFactor (p Q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (actualSparseApScale p Q)*
  (ENNReal.ofReal (actualDoobFactor p))^(1/p)*
  (ENNReal.ofReal (actualDoobFactor (p/(p-1))))^(1/(p/(p-1)))

theorem actual_sparse_relative_trunc_extend {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (n : ι→ℕ) (A : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ)
    {p : ℝ} (hp : 0<p) (C : ℝ≥0∞)
    (hbounded : ∀ (F : Ω→ℝ),Measurable F→Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))→
      (∀ x,0≤F x)→(∃ T:ℝ,0≤T ∧ ∀ x,F x≤T)→
      (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x))^p)
        ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      C*(∫⁻ x,ENNReal.ofReal (F x^p) ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞)))^(1/p))
    (F : Ω→ℝ) (hFm : Measurable F)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x))^p)
        ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      C*(∫⁻ x,ENNReal.ofReal (F x^p) ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞)))^(1/p) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let U := fun (k:ℕ) x=>min (F x) (k:ℝ)
  let f := fun k x=>(σ x:ℝ)*U k x
  let g := fun x=>(σ x:ℝ)*F x
  let B := C*(∫⁻ x,ENNReal.ofReal (F x^p) ∂ν)^(1/p)
  have hUm (k:ℕ) : Measurable (U k) := hFm.min measurable_const
  have hU0 (k:ℕ) (x:Ω) : 0≤U k x := le_min (hFn x) (Nat.cast_nonneg k)
  have hUi (k:ℕ) : Integrable (U k) ν :=
    hF.mono' (hUm k).aestronglyMeasurable (Eventually.of_forall (fun x=>by
      rw [Real.norm_of_nonneg (hU0 k x)]; exact min_le_left _ _))
  have hgi : Integrable g μ := (integrable_withDensity_iff_integrable_smul hσ).mp hF
  have hfi (k:ℕ) : Integrable (f k) μ := (integrable_withDensity_iff_integrable_smul hσ).mp (hUi k)
  have hf0 (k:ℕ) (x:Ω) : 0≤f k x := mul_nonneg (σ x).coe_nonneg (hU0 k x)
  have hg0 (x:Ω) : 0≤g x := mul_nonneg (σ x).coe_nonneg (hFn x)
  have hfmono (x:Ω) : Monotone (fun k=>f k x) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (by exact_mod_cast hab)) (σ x).coe_nonneg
  have hfle (k:ℕ) (x:Ω) : f k x≤g x := mul_le_mul_of_nonneg_left (min_le_left _ _) (σ x).coe_nonneg
  have hlim (x:Ω) : (⨆ k:ℕ,ENNReal.ofReal (f k x))=ENNReal.ofReal (g x) := by
    apply le_antisymm (iSup_le (fun k=>ENNReal.ofReal_le_ofReal (hfle k x)))
    obtain ⟨k,hk⟩ := exists_nat_ge (F x)
    apply le_iSup_of_le k
    dsimp [f,g,U]; rw [min_eq_left hk]
  have hM := actual_sparseAveraging_moment_limit μ η (withDensity_absolutelyContinuous μ _) filt n A hA
    f g hfi hgi hf0 hg0 hfmono hfle (Eventually.of_forall hlim) hp
  have hb (k:ℕ) : (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (f k) x))^p) ∂η)^(1/p)≤B := by
    apply (hbounded (U k) (hUm k) (hUi k) (hU0 k) ⟨k,Nat.cast_nonneg _,fun x=>min_le_right _ _⟩).trans
    apply mul_le_mul_left'
    apply ENNReal.rpow_le_rpow _ (by positivity)
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hU0 k x) (min_le_left _ _) hp.le)
  have hb' (k:ℕ) : (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (f k) x))^p) ∂η)≤B^p := by
    have H := ENNReal.rpow_le_rpow (hb k) hp.le
    rwa [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one] at H
  change (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A g x))^p) ∂η)^(1/p)≤B
  rw [hM]
  have Hb := ENNReal.rpow_le_rpow (iSup_le hb') (by positivity : 0≤1/p)
  rwa [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at Hb

/-- Finite positive weights, arbitrary integrable nonnegative relative
input, and the exact A_p exponent of W6, for every p>1. -/
theorem actual_sparse_weighted_norm_finite {ι : Type*} [Fintype ι]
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
    {p Q : ℝ} (hp : 1<p) (hQ : 0≤Q)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : ∀ k≤N,∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x*
      (μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q)
    (F : Ω→ℝ) (hFm : Measurable F)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (fun x=>(σ x:ℝ)*F x) x))^p)
         ∂μ.withDensity (fun x=>(w x:ℝ≥0∞)))^(1/p)≤
      actualSparseFactor p Q*(∫⁻ x,ENNReal.ofReal (F x^p)
        ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞)))^(1/p) := by
  have hp0 : 0<p := by linarith
  apply actual_sparse_relative_trunc_extend μ filt n A hA σ w hσ hp0 (actualSparseFactor p Q) _ F hFm hF hFn
  intro G hGm hG hGn hGb
  obtain ⟨T,hT,hGT⟩ := hGb
  by_cases H : 2≤p
  · apply (actual_sparse_weighted_norm_pge2_bounded μ filt N n hn A E hA hE hEA hd hbudget σ w hσ hw
      hσp hwp hσi hwi H hQ hT hdual hAp G hGm hG hGn hGT).trans
    unfold actualSparseFactor actualSparseApScale
    rw [if_pos H,ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p)]
    exact le_of_eq (by ac_rfl)
  · apply (actual_sparse_weighted_norm_plt2_bounded μ filt N n hn A E hA hE hEA hd hbudget σ w hσ hw
      hσp hwp hσi hwi hp (lt_of_not_ge H) hQ hT hdual hAp G hGm hG hGn hGT).trans
    unfold actualSparseFactor actualSparseApScale
    rw [if_neg H,ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p)]
    exact le_of_eq (by ac_rfl)

end
end R256.Actual
