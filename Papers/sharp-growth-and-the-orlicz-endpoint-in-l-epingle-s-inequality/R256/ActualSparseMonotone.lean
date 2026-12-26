import R256.ActualCondExpMonotone

/-! Actual finite sparse averaging respects monotone limits of true
nonnegative integrable terminal inputs. Thus the finite-density
weighted W6 bounded-receiver result can pass to arbitrary
integrable relative input, without assuming output integrability. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_sparseAveraging_mono_limit {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω)
    (f : ℕ→Ω→ℝ) (g : Ω→ℝ) (hfi : ∀ k,Integrable (f k) μ) (hgi : Integrable g μ)
    (hfn : ∀ k x,0≤f k x) (hgn : ∀ x,0≤g x)
    (hfmono : ∀ x,Monotone (fun k=>f k x)) (hfle : ∀ k x,f k x≤g x)
    (hflim : ∀ᵐ x ∂μ,(⨆ k:ℕ,ENNReal.ofReal (f k x))=ENNReal.ofReal (g x)) :
    ∀ᵐ x ∂μ,Monotone (fun k=>ENNReal.ofReal (actualSparseAveraging μ filt n A (f k) x)) ∧
      (⨆ k:ℕ,ENNReal.ofReal (actualSparseAveraging μ filt n A (f k) x))=
        ENNReal.ofReal (actualSparseAveraging μ filt n A g x) := by
  let L := fun j k=>μ[f k|filt (n j)]
  let R := fun j=>μ[g|filt (n j)]
  have hL0 (j:ι) (k:ℕ) : ∀ᵐ x ∂μ,0≤L j k x := condExp_nonneg (Eventually.of_forall (hfn k))
  have hR0 (j:ι) : ∀ᵐ x ∂μ,0≤R j x := condExp_nonneg (Eventually.of_forall hgn)
  have hLmono (j:ι) (k:ℕ) : ∀ᵐ x ∂μ,L j k x≤L j (k+1) x :=
    condExp_mono (hfi k) (hfi (k+1)) (Eventually.of_forall (fun x=>hfmono x (Nat.le_succ k)))
  have hCL (j:ι) := actual_condExp_pos_mono_limit μ (filt.le (n j)) f g hfi hgi hfn hgn hfmono hfle hflim
  filter_upwards [ae_all_iff.mpr (fun j=>ae_all_iff.mpr (hL0 j)),ae_all_iff.mpr hR0,
    ae_all_iff.mpr (fun j=>ae_all_iff.mpr (hLmono j)),ae_all_iff.mpr hCL] with x h0 hr0 hmon hlim
  let d := fun j k=>ENNReal.ofReal ((A j).indicator (L j k) x)
  let e := fun j=>ENNReal.ofReal ((A j).indicator (R j) x)
  have hdmono (j:ι) : Monotone (d j) := by
    apply monotone_nat_of_le_succ
    intro k
    by_cases H : x∈A j
    · simp [d,H,hmon j k,ENNReal.ofReal_le_ofReal (hmon j k)]
    · simp [d,H]
  have he (j:ι) : (⨆ k,d j k)=e j := by
    by_cases H : x∈A j
    · simp only [d,e,indicator_of_mem H]; exact hlim j
    · simp [d,e,H]
  have hAeq (k : ℕ) : ENNReal.ofReal (actualSparseAveraging μ filt n A (f k) x)=∑ j:ι,d j k := by
    unfold actualSparseAveraging
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>by by_cases H : x∈A j <;> simp [H,h0 j k,L])]
  have hBeq : ENNReal.ofReal (actualSparseAveraging μ filt n A g x)=∑ j:ι,e j := by
    unfold actualSparseAveraging
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>by by_cases H : x∈A j <;> simp [H,hr0 j,R])]
  simp_rw [hAeq,hBeq]
  constructor
  · intro a b hab
    exact Finset.sum_le_sum (fun j _=>hdmono j hab)
  · rw [←ENNReal.finsetSum_iSup_of_monotone hdmono]
    simp_rw [he]

theorem actual_ennreal_rpow_iSup_pos (f : ℕ→ℝ≥0∞) {p : ℝ} (hp : 0<p) :
    (⨆ k,f k)^p=⨆ k,(f k)^p := by
  apply le_antisymm
  · have H : (⨆ k,f k)≤(⨆ k,(f k)^p)^(1/p) := by
      apply iSup_le
      intro k
      have h := ENNReal.rpow_le_rpow (le_iSup (fun k=>(f k)^p) k) (by positivity : 0≤1/p)
      rwa [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at h
    have H' := ENNReal.rpow_le_rpow H hp.le
    rwa [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp,ENNReal.rpow_one] at H'
  · exact iSup_le (fun k=>ENNReal.rpow_le_rpow (le_iSup f k) hp.le)

theorem actual_sparseAveraging_moment_limit {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Ω) (hν : ν≪μ)
    (filt : Filtration ℕ m0) (n : ι→ℕ) (A : ι→Set Ω) (hA : ∀ j,MeasurableSet[filt (n j)] (A j))
    (f : ℕ→Ω→ℝ) (g : Ω→ℝ) (hfi : ∀ k,Integrable (f k) μ) (hgi : Integrable g μ)
    (hfn : ∀ k x,0≤f k x) (hgn : ∀ x,0≤g x)
    (hfmono : ∀ x,Monotone (fun k=>f k x)) (hfle : ∀ k x,f k x≤g x)
    (hflim : ∀ᵐ x ∂μ,(⨆ k:ℕ,ENNReal.ofReal (f k x))=ENNReal.ofReal (g x))
    {p : ℝ} (hp : 0<p) :
    (∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A g x))^p) ∂ν)=
      ⨆ k:ℕ,∫⁻ x,ENNReal.ofReal ((max 0 (actualSparseAveraging μ filt n A (f k) x))^p) ∂ν := by
  let S := fun k=>actualSparseAveraging μ filt n A (f k)
  let T := actualSparseAveraging μ filt n A g
  let V := fun k x=>ENNReal.ofReal (S k x)^p
  have hce : ∀ᵐ x ∂ν,Monotone (fun k=>ENNReal.ofReal (S k x)) ∧
      (⨆ k:ℕ,ENNReal.ofReal (S k x))=ENNReal.ofReal (T x) := hν.ae_le (actual_sparseAveraging_mono_limit μ filt n A f g hfi hgi hfn hgn hfmono hfle hflim)
  have he (a:ℝ) : ENNReal.ofReal ((max 0 a)^p)=ENNReal.ofReal a^p := by
    rw [←ENNReal.ofReal_rpow_of_nonneg (le_max_left _ _) hp.le]
    congr 1
    by_cases H : 0≤a
    · rw [max_eq_right H]
    · rw [max_eq_left (le_of_not_ge H),ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge H)]
  simp_rw [he]
  have hVm (k:ℕ) : Measurable (V k) :=
    (ENNReal.measurable_ofReal.comp (actualSparseAveraging_measurable μ filt n A hA (f k))).pow_const _
  have hmono : ∀ᵐ x ∂ν,Monotone (fun k=>V k x) := hce.mono (fun x hx a b hab=>
    ENNReal.rpow_le_rpow (hx.1 hab) hp.le)
  rw [←lintegral_iSup' (fun k=>(hVm k).aemeasurable) hmono]
  apply lintegral_congr_ae
  filter_upwards [hce] with x hx
  change ENNReal.ofReal (T x)^p=(⨆ k:ℕ,ENNReal.ofReal (S k x)^p)
  rw [←hx.2,actual_ennreal_rpow_iSup_pos _ hp]

end
end R256.Actual
