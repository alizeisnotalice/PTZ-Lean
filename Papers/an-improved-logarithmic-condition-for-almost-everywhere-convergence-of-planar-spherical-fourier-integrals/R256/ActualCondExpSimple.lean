import R256.ActualAtomAverage

/-! Actual L² conditional expectations approximated by genuine finite
simple functions measurable at the same original filtration level.
Trimmed measure is used only for the approximation; error is returned
to the original probability space. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω:Type*} [m0:MeasurableSpace Ω]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actual_L2_lintegral (μ:Measure Ω) (f:Ω→H) :
    (∫⁻ x,ENNReal.ofReal (‖f x‖^2) ∂μ)=(eLpNorm f 2 μ)^2 := by
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠⊤)]
  norm_num only [ENNReal.toReal_ofNat]
  have H:=lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ:=μ) (f:=f) (q:=2) (by norm_num)
  simpa only [ENNReal.rpow_two] using H

theorem actual_L2_square_integral (μ:Measure Ω) (f:Ω→H) (hf:MemLp f 2 μ) :
    ENNReal.ofReal (∫ x,‖f x‖^2 ∂μ)=(eLpNorm f 2 μ)^2 := by
  rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hf.1).mp hf)
    (Eventually.of_forall (fun _=>sq_nonneg _)),actual_L2_lintegral]

theorem actual_condExp_simple_L2_approx (μ:Measure Ω) [IsFiniteMeasure μ]
    (m:MeasurableSpace Ω) (hm:m ≤ m0) (f:Ω→H) (hf:MemLp f 2 μ)
    {ε:ℝ} (hε:0 < ε) :
    ∃ g:@SimpleFunc Ω m H,
      MemLp (@SimpleFunc.toFun Ω m H g) 2 μ ∧
      (∫ x,‖μ[f|m] x-@SimpleFunc.toFun Ω m H g x‖^2 ∂μ)≤ε^2 := by
  let M:=μ[f|m]
  have hM:MemLp M 2 μ := hf.condExp
  have hMs:StronglyMeasurable[m] M := stronglyMeasurable_condExp
  let ν:=μ.trim hm
  have hMt:MemLp M 2 ν := by
    refine ⟨hMs.aestronglyMeasurable,?_⟩
    rw [eLpNorm_trim hm hMs]
    exact hM.2
  obtain ⟨g,hg,hgP⟩ := hMt.exists_simpleFunc_eLpNorm_sub_lt (by norm_num : (2:ℝ≥0∞)≠⊤)
    (ε:=ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε).ne'
  let g' := @SimpleFunc.toFun Ω m H g
  have hgS : StronglyMeasurable[m] g' := @SimpleFunc.stronglyMeasurable Ω H m _ g
  have hgLp : MemLp g' 2 μ := memLp_of_memLp_trim hm hgP
  have hErr : eLpNorm (M-g') 2 μ<ENNReal.ofReal ε := by
    rw [←eLpNorm_trim hm (hMs.sub hgS)]
    exact hg
  have HH := pow_le_pow_left' hErr.le 2
  have heq := actual_L2_square_integral (m0:=m0) μ (M-g') (hM.sub hgLp)
  rw [←heq,←ENNReal.ofReal_pow hε.le] at HH
  exact ⟨g,hgLp,(ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).mp HH⟩

end
end R256.Actual
