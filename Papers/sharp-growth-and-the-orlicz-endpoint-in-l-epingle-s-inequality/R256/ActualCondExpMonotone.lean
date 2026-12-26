import R256.ActualSparseDualExponent

/-! Genuine positive conditional-expectation monotone convergence
for finite real integrable limits. No assumption that the chosen
versions converge on a sample-dependent exceptional set. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}

theorem actual_condExp_pos_mono_limit (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (f : ℕ→Ω→ℝ) (g : Ω→ℝ)
    (hfi : ∀ n,Integrable (f n) μ) (hgi : Integrable g μ)
    (hfn : ∀ n x,0≤f n x) (hgn : ∀ x,0≤g x)
    (hfmono : ∀ x,Monotone (fun n=>f n x)) (hfle : ∀ n x,f n x≤g x)
    (hflim : ∀ᵐ x ∂μ,(⨆ n:ℕ,ENNReal.ofReal (f n x))=ENNReal.ofReal (g x)) :
    (fun x=>⨆ n:ℕ,ENNReal.ofReal (μ[f n|m] x))=ᵐ[μ] fun x=>ENNReal.ofReal (μ[g|m] x) := by
  let U := fun n x=>ENNReal.ofReal (μ[f n|m] x)
  let V := fun x=>ENNReal.ofReal (μ[g|m] x)
  have hUn (n:ℕ) : 0≤ᵐ[μ] μ[f n|m] := condExp_nonneg (Eventually.of_forall (hfn n))
  have hVn : 0≤ᵐ[μ] μ[g|m] := condExp_nonneg (Eventually.of_forall hgn)
  have hUm (n:ℕ) : Measurable[m0] (U n) := ENNReal.measurable_ofReal.comp
    (stronglyMeasurable_condExp.mono hm).measurable
  have hVm : Measurable[m0] V := ENNReal.measurable_ofReal.comp
    (stronglyMeasurable_condExp.mono hm).measurable
  have hUmono (n:ℕ) : ∀ᵐ x ∂μ,U n x≤U (n+1) x := by
    filter_upwards [condExp_mono (m:=m) (hfi n) (hfi (n+1))
      (Eventually.of_forall (fun x=>hfmono x (Nat.le_succ n)))] with x hx
    exact ENNReal.ofReal_le_ofReal hx
  have hUV (n:ℕ) : ∀ᵐ x ∂μ,U n x≤V x := by
    filter_upwards [condExp_mono (m:=m) (hfi n) hgi (Eventually.of_forall (hfle n))] with x hx
    exact ENNReal.ofReal_le_ofReal hx
  have hsup : (fun x=>⨆ n,U n x)≤ᵐ[μ] V := by
    filter_upwards [ae_all_iff.mpr hUV] with x hx using iSup_le hx
  have hIntegral (n:ℕ) : (∫⁻ x,U n x ∂μ)=∫⁻ x,ENNReal.ofReal (f n x) ∂μ := by
    rw [←ofReal_integral_eq_lintegral_ofReal integrable_condExp (hUn n),
      ←ofReal_integral_eq_lintegral_ofReal (hfi n) (Eventually.of_forall (hfn n)),integral_condExp hm]
  have hVI : (∫⁻ x,V x ∂μ)=∫⁻ x,ENNReal.ofReal (g x) ∂μ := by
    rw [←ofReal_integral_eq_lintegral_ofReal integrable_condExp hVn,
      ←ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgn),integral_condExp hm]
  have hI : (∫⁻ x,⨆ n,U n x ∂μ)=∫⁻ x,V x ∂μ := by
    rw [lintegral_iSup_ae hUm hUmono]
    simp_rw [hIntegral]
    rw [←lintegral_iSup' (fun n=>(hfi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall (fun x n k hnk=>ENNReal.ofReal_le_ofReal (hfmono x hnk)))]
    exact (lintegral_congr_ae hflim).trans hVI.symm
  apply ae_eq_of_ae_le_of_lintegral_le hsup
  · rw [hI,←ofReal_integral_eq_lintegral_ofReal integrable_condExp hVn]
    exact ENNReal.ofReal_ne_top
  · exact hVm.aemeasurable
  · exact hI.symm.le

end
end R256.Actual
