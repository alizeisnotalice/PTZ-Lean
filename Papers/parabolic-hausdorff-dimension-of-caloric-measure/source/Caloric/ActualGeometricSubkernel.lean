import Caloric.ActualStateFutureBind
import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual measurable subkernel iteration and geometric mass decay.
This handles state distributions without falsely assuming successive
release trials are independent. Statewise retention bound and the
separate actual state/future law suffice. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Function

variable {S:Type*} [MeasurableSpace S]

def iterateSubkernel (K:S→Measure S) (μ:Measure S) : ℕ→Measure S :=
  Nat.rec μ (fun _ M=>M.bind K)

lemma iterateSubkernel_zero (K:S→Measure S) (μ:Measure S) :
    iterateSubkernel K μ 0=μ := rfl

lemma iterateSubkernel_succ (K:S→Measure S) (μ:Measure S) (n:ℕ) :
    iterateSubkernel K μ (n+1)=(iterateSubkernel K μ n).bind K := rfl

theorem actual_subkernel_mass_decay (K:S→Measure S) (hK:Measurable K)
    (μ:Measure S) {r:ℝ≥0∞} (h:∀ s,K s univ≤r) (n:ℕ) :
    iterateSubkernel K μ n univ≤μ univ*r^n := by
  induction n with
  | zero => simp [iterateSubkernel_zero]
  | succ n ih =>
    rw [iterateSubkernel_succ,Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    calc
      _≤∫⁻ s,r ∂iterateSubkernel K μ n := lintegral_mono h
      _=r*iterateSubkernel K μ n univ := by rw [lintegral_const]
      _≤r*(μ univ*r^n) := mul_le_mul_right ih _
      _=_ := by rw [pow_succ];ac_rfl

theorem actual_subkernel_expected_visits (K:S→Measure S) (hK:Measurable K)
    (μ:Measure S) {r:ℝ≥0∞} (h:∀ s,K s univ≤r) :
    (∑' n:ℕ,iterateSubkernel K μ n univ)≤μ univ*(1-r)⁻¹ := by
  calc
    _≤∑' n:ℕ,μ univ*r^n := ENNReal.tsum_le_tsum (actual_subkernel_mass_decay K hK μ h)
    _=_ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

theorem actual_subkernel_survival_zero (K:S→Measure S) (hK:Measurable K)
    (μ:Measure S) (hμ:μ univ<∞) {r:ℝ≥0∞} (hr:r<1) (h:∀ s,K s univ≤r) :
    Tendsto (fun n:ℕ=>iterateSubkernel K μ n univ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
  · have hs := ENNReal.Tendsto.const_mul (a:=μ univ) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (Or.inr hμ.ne)
    simpa using hs
  · exact Filter.Eventually.of_forall (fun _=>zero_le)
  · exact Filter.Eventually.of_forall (actual_subkernel_mass_decay K hK μ h)

theorem actual_one_seventh_release_count (K:S→Measure S) (hK:Measurable K)
    (μ:Measure S) (hμ:μ univ≤1) (h:∀ s,K s univ≤1/7) :
    (∑' n:ℕ,iterateSubkernel K μ n univ)≤7/6 := by
  apply (actual_subkernel_expected_visits K hK μ h).trans
  calc
    _≤1*((1:ℝ≥0∞)-1/7)⁻¹ := mul_le_mul_left hμ _
    _=7/6 := by
      rw [one_mul]
      have h1:(1/7:ℝ≥0∞)=ENNReal.ofReal (1/7:ℝ):=by
        rw [ENNReal.ofReal_div_of_pos (by norm_num:0<(7:ℝ))]
        norm_num
      have h2:(7/6:ℝ≥0∞)=ENNReal.ofReal (7/6:ℝ):=by
        rw [ENNReal.ofReal_div_of_pos (by norm_num:0<(6:ℝ))]
        norm_num
      rw [h1,h2,←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ (by norm_num:0≤(1/7:ℝ)),
        ←ENNReal.ofReal_inv_of_pos (by norm_num:0<(1-1/7:ℝ))]
      norm_num

end Caloric.Actual
