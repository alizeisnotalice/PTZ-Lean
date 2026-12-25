import Mathlib
namespace R367
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

lemma nonatomic_prob_cdf_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    Continuous ((cdf μ) : ℝ→ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim,(cdf μ).rightLim_eq]
  have h := StieltjesFunction.measure_singleton (cdf μ) x
  rw [measure_cdf,measure_singleton,eq_comm,ENNReal.ofReal_eq_zero] at h
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) (sub_nonpos.mp h)

lemma nonatomic_prob_cdf_surj (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {r : ℝ} (hr0 : 0<r) (hr1 : r<1) :
    ∃ c : ℝ, cdf μ c = r := by
  have hl := (tendsto_cdf_atBot μ).eventually (gt_mem_nhds hr0)
  have hh := (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hr1)
  obtain ⟨a,ha⟩ := hl.exists
  obtain ⟨b,hb⟩ := hh.exists
  have ha' : cdf μ a < r := ha
  have hb' : r < cdf μ b := hb
  exact intermediate_value_univ a b (nonatomic_prob_cdf_continuous μ) ⟨ha'.le,hb'.le⟩

/-- Every finite atomless measure on the real line has an actual half-mass cut. -/
theorem nonatomic_half_cut (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ] :
    ∃ c : ℝ, μ (Iic c) = μ univ / 2 ∧ μ (Ioi c) = μ univ / 2 := by
  by_cases hz : μ univ = 0
  · rw [Measure.measure_univ_eq_zero] at hz
    subst μ
    exact ⟨0,by simp⟩
  let ν : Measure ℝ := (μ univ)⁻¹ • μ
  haveI : IsProbabilityMeasure ν := ⟨by
    simp only [ν,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hz (measure_ne_top μ _)⟩
  haveI : NoAtoms ν := ⟨fun x=>by simp [ν,Measure.smul_apply,measure_singleton]⟩
  obtain ⟨c,hc⟩ := nonatomic_prob_cdf_surj ν (r:=1/2) (by norm_num) (by norm_num)
  have h := ofReal_cdf ν c
  rw [hc] at h
  change ENNReal.ofReal (1/2) = (μ univ)⁻¹ * μ (Iic c) at h
  have hmul : μ univ * ENNReal.ofReal (1/2) = μ (Iic c) := by
    rw [h,← mul_assoc,ENNReal.mul_inv_cancel hz (measure_ne_top μ _),one_mul]
  have hhalf : (ENNReal.ofReal (1/2)) = (2:ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num [div_eq_mul_inv]
  refine ⟨c, ?_, ?_⟩
  · rw [div_eq_mul_inv,← hhalf,hmul]
  · have hI : μ (Iic c) = μ univ /2 := by rw [div_eq_mul_inv,← hhalf,hmul]
    have hcpl : Ioi c = (Iic c)ᶜ := by ext x; simp
    rw [hcpl,measure_compl measurableSet_Iic (measure_ne_top μ _),hI]
    exact ENNReal.sub_eq_of_eq_add (by finiteness) (by rw [ENNReal.add_halves])

end
end R367
