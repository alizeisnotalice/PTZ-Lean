import Caloric.ActualHeatTrace

/-! Positive cutoff derivative is an actual approximate identity at
time 0. Boundary mass comes from the proved heat-law trace at 0,
not a distributional axiom. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

def actualTimeSequence (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹

theorem actualTimeSequence_pos (j : ℕ) : 0<actualTimeSequence j := by
  unfold actualTimeSequence;positivity

theorem actualTimeSequence_tendsto :
    Tendsto actualTimeSequence atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem actual_positive_cut_approx_identity {A : ℝ→ℝ} (hA : Continuous A) :
    Tendsto (fun j : ℕ=>∫ t,deriv (positiveTimeCut (actualTimeSequence j)) t*A t)
      atTop (𝓝 (A 0)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hδ' : 0<δ/2 := by positivity
  obtain ⟨r,hr,hAnear⟩ := Metric.continuousAt_iff.mp (hA.continuousAt (x:=0)) (δ/2) hδ'
  have hεev : ∀ᶠ j : ℕ in atTop,actualTimeSequence j<r/2 := by
    exact actualTimeSequence_tendsto.eventually_lt_const (by positivity)
  filter_upwards [hεev] with j hj
  let ε := actualTimeSequence j
  let q := deriv (positiveTimeCut ε)
  have hε : 0<ε := actualTimeSequence_pos j
  have hq : Continuous q :=
    (positiveTimeCut_contDiff.of_le (show (1:WithTop ℕ∞)≤↑(⊤:ℕ∞) by norm_num)).continuous_deriv (by norm_num)
  have hqc := positiveTimeCut_deriv_compact hε
  have hqi : Integrable q := hq.integrable_of_hasCompactSupport hqc
  have hqA : Integrable (fun t=>q t*(A t-A 0)) :=
    (hq.mul (hA.sub continuous_const)).integrable_of_hasCompactSupport hqc.mul_right
  have hnorm : ∀ t : ℝ,‖q t*(A t-A 0)‖≤q t*(δ/2) := by
    intro t
    by_cases ht:t∈Icc ε (2*ε)
    · have htpos : 0<t := hε.trans_le ht.1
      have htR : dist t 0<r := by
        rw [Real.dist_eq,sub_zero,abs_of_pos htpos]
        linarith [ht.2]
      have hD := hAnear htR
      rw [Real.dist_eq] at hD
      rw [norm_mul,Real.norm_of_nonneg (positiveTimeCut_deriv_nonneg hε t),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hD.le (positiveTimeCut_deriv_nonneg hε t)
    · have h0 : q t=0 := positiveTimeCut_deriv_off hε ht
      simp [h0]
  have hB : ‖∫ t,q t*(A t-A 0)‖≤δ/2 := by
    calc
      _≤∫ t,‖q t*(A t-A 0)‖ := norm_integral_le_integral_norm _
      _≤∫ t,q t*(δ/2) := integral_mono hqA.norm (hqi.mul_const _) hnorm
      _=_ := by rw [integral_mul_const,positiveTimeCut_deriv_integral_one hε,one_mul]
  have he : (∫ t,q t*(A t-A 0))=(∫ t,q t*A t)-A 0 := by
    have hi : Integrable (fun t=>q t*A t) := (hq.mul hA).integrable_of_hasCompactSupport hqc.mul_right
    simp_rw [mul_sub]
    rw [integral_sub hi (hqi.mul_const _),integral_mul_const,positiveTimeCut_deriv_integral_one hε,one_mul]
  rw [he,Real.norm_eq_abs] at hB
  rw [Real.dist_eq]
  exact hB.trans_lt (by linarith)

theorem actual_heat_trace_cut_limit {n : ℕ} {q : Spatial n×ℝ→ℝ}
    (hq : Continuous q) (hqc : HasCompactSupport q) :
    Tendsto (fun j : ℕ=>
      ∫ t,deriv (positiveTimeCut (actualTimeSequence j)) t*
        actualHeatTrace q (Real.toNNReal t)) atTop (𝓝 (q (0,0))) := by
  let A (t : ℝ) := actualHeatTrace q (Real.toNNReal t)
  have hA := (actualHeatTrace_continuous hq hqc).comp continuous_real_toNNReal
  have he : A 0=q (0,0) := by simp [A,actualHeatTrace_zero]
  exact he ▸ actual_positive_cut_approx_identity hA

end Caloric.Actual
