import R256.ActualR256Final

/-! Explicit unweighted specialization and nonvacuous Gaussian witnesses
for the two unchanged numbered statements of the public v3 manuscript. -/
namespace R256.Actual
open MeasureTheory ProbabilityTheory Set Real TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_R256_endpoint_unweighted (μ:Measure Ω) [IsProbabilityMeasure μ]
    (filt:Filtration ℕ (inferInstance : MeasurableSpace Ω))
    {p:ℝ} (hp:1<p) (f:Ω→H) (hf:Integrable f μ) (hfp:MemLp f (ENNReal.ofReal p) μ) :
    positiveStrongNorm p μ (fun x=>variationLux orliczPsi (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (actualR256Cp p)*eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0:0<p:=by linarith
  have hI:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun _=>1))≠⊤:=by
    rw [withDensity_const,one_smul]
    intro he
    have H := actual_R256_input_LpNorm_eq μ f hp0
    rw [he,ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at H
    exact hfp.2.ne H.symm
  have hW:∀ᵐ x ∂μ,0<(1:ℝ≥0∞) ∧ (1:ℝ≥0∞)≠⊤:=ae_of_all _ (fun _=>⟨zero_lt_one,ENNReal.one_ne_top⟩)
  have h := actual_R256_endpoint_weighted μ filt hp (fun _=>1) measurable_const.aemeasurable hW
      (by rw [actualAp_one];exact ENNReal.one_ne_top) f hf hI
  rw [withDensity_const,one_smul,actualAp_one,ENNReal.one_rpow,mul_one,actual_R256_input_LpNorm_eq μ f hp0] at h
  exact h

theorem actual_R256_growth_unweighted (μ:Measure Ω) [IsProbabilityMeasure μ]
    (filt:Filtration ℕ (inferInstance : MeasurableSpace Ω))
    {p r:ℝ} (hp:1<p) (hr:2<r) (f:Ω→H) (hf:Integrable f μ) (hfp:MemLp f (ENNReal.ofReal p) μ) :
    positiveStrongNorm p μ (fun x=>variationR r (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (allGrowthC*growthA r)*(ENNReal.ofReal (actualR256Cp p)*eLpNorm f (ENNReal.ofReal p) μ) := by
  have hp0:0<p:=by linarith
  have hI:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity (fun _=>1))≠⊤:=by
    rw [withDensity_const,one_smul]
    intro he
    have H := actual_R256_input_LpNorm_eq μ f hp0
    rw [he,ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at H
    exact hfp.2.ne H.symm
  have hW:∀ᵐ x ∂μ,0<(1:ℝ≥0∞) ∧ (1:ℝ≥0∞)≠⊤:=ae_of_all _ (fun _=>⟨zero_lt_one,ENNReal.one_ne_top⟩)
  have h := actual_R256_growth_weighted μ filt hp hr (fun _=>1) measurable_const.aemeasurable hW
      (by rw [actualAp_one];exact ENNReal.one_ne_top) f hf hI
  rw [withDensity_const,one_smul,actualAp_one,ENNReal.one_rpow,mul_one,actual_R256_input_LpNorm_eq μ f hp0] at h
  exact h

lemma standardGaussian_eLpNorm_pos {p:ℝ≥0∞} (hp:p≠0):
    0<eLpNorm id p (gaussianReal 0 1):=by
  by_contra! h
  have heq:eLpNorm id p (gaussianReal 0 1)=0:=le_antisymm h bot_le
  have hae:(id:ℝ→ℝ)=ᵐ[gaussianReal 0 1] 0:=
    (eLpNorm_eq_zero_iff stronglyMeasurable_id.aestronglyMeasurable hp).mp heq
  have hvol:(id:ℝ→ℝ)=ᵐ[volume] 0:=(gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hae
  have hnull:volume {x:ℝ|x≠0}=0:=by
    simpa only [Filter.EventuallyEq,ae_iff,id_eq,Pi.zero_apply] using hvol
  have hc:volume (Ioo (1:ℝ) 2)=0:=le_antisymm
    ((measure_mono (show Ioo (1:ℝ) 2⊆{x:ℝ|x≠0} from fun x hx=>ne_of_gt (zero_lt_one.trans hx.1))).trans_eq hnull) bot_le
  rw [Real.volume_Ioo] at hc
  norm_num at hc

lemma gaussian_terminal_eLpNorm_nonzero {N:ℕ} (hN:0<N) {p:ℝ≥0∞} (hp:p≠0):
    0<eLpNorm (gPartial N N) p (gMeasure N 1):=by
  rw [gaussian_terminal_eLpNorm]
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN : 0<(N:ℝ))),standardGaussian_eLpNorm_pos hp⟩

lemma gaussian_terminal_eLpNorm_finite (N:ℕ) {p:ℝ≥0∞} (hp:p≠⊤):
    eLpNorm (gPartial N N) p (gMeasure N 1)≠⊤:=by
  rw [gaussian_terminal_eLpNorm]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_id_gaussianReal' (μ:=0) (v:=1) _ hp).2.ne

/-- Nontrivial matching Gaussian lower norm statements, including explicit
strictly positive finite denominators and the genuine finite time model. -/
theorem actual_public_growth_lower (r p:ℝ) (hr:2<r) (hp:1<p)
    (hnear:Real.exp 16+201≤1/(r-2)) :
    let N:ℕ:=2^(Nat.floor (1/(r-2)))
    0<N ∧
    0<eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1) ∧
    eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1)≠⊤ ∧
    0<eLpNorm (gPartial N N) 1 (gMeasure N 1) ∧
    eLpNorm (gPartial N N) 1 (gMeasure N 1)≠⊤ ∧
    ENNReal.ofReal (gaussianGrowthLowerC p*growthA r)*
      eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1)≤
        positiveStrongNorm p (gMeasure N 1)
          (fun x=>variationR r (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)) ∧
    ENNReal.ofReal (gaussianGrowthLowerC 1*growthA r)*
      eLpNorm (gPartial N N) 1 (gMeasure N 1)≤
        positiveWeakOne (gMeasure N 1)
          (fun x=>variationR r (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)):=by
  dsimp only
  have hN:0<(2:ℕ)^(Nat.floor (1/(r-2))):=by positivity
  have hpp:0<p:=by linarith
  exact ⟨hN,gaussian_terminal_eLpNorm_nonzero hN (ENNReal.ofReal_ne_zero_iff.mpr hpp),
    gaussian_terminal_eLpNorm_finite _ ENNReal.ofReal_ne_top,
    gaussian_terminal_eLpNorm_nonzero hN one_ne_zero,gaussian_terminal_eLpNorm_finite _ ENNReal.one_ne_top,
    actual_gaussian_growth_norm_lower r p hr hp.le hnear⟩

end
end R256.Actual
