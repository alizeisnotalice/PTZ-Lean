import R407.GPPWResolventSeries
import R407.GPPWRadialLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace R407
open scoped BigOperators
open Filter Topology Finset MeasureTheory
noncomputable section

lemma gppwPSum_cont (N:ℕ) (z:ℂ):Continuous (gppwPSum N z) := by
  unfold gppwPSum
  apply continuous_finset_sum
  intro n hn
  exact continuous_const.mul (Complex.continuous_ofReal.comp ((gppwP_continuous n).comp Real.continuous_cos))
lemma gppwPSum_tendsto {z:ℂ} (hz:‖z‖<1) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi):
    Tendsto (fun N:ℕ=>gppwPSum (N+3) z θ) atTop (𝓝 (gppwResolvent z θ)) := by
  let r := ‖z‖
  have hr : 0≤r := norm_nonneg _
  have h1 : r<1 := hz
  have h0 : Tendsto (fun n:ℕ=>r^n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr h1
  have hN : Tendsto (fun n:ℕ=>(n:ℝ)*r^n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hr h1
  have hA : Tendsto (fun n:ℕ=>r^n*(2*((n:ℝ)+1))) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x:=(2:ℝ))).mul (hN.add h0) using 1
    · funext n
      ring
    · simp
  have hB : Tendsto (fun n:ℕ=>r^n*(2*((n:ℝ)+2))) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x:=(2:ℝ))).mul (hN.add ((tendsto_const_nhds (x:=(2:ℝ))).mul h0)) using 1
    · funext n
      ring
    · simp
  have hB' : Tendsto (fun n:ℕ=>r^n*(2*((n:ℝ)+1))) atTop (𝓝 0) := hA
  have hA3:=hA.comp (tendsto_add_atTop_nat 3)
  have hA4:=hA.comp (tendsto_add_atTop_nat 4)
  have hEr : Tendsto (fun n:ℕ=>(r^(n+3)*(2*((↑(n+3):ℝ)+1))+
      r^(n+4)*(2*((↑(n+2):ℝ)+1)))/(1-r)^2) atTop (𝓝 0) := by
    have hsmall : Tendsto (fun n:ℕ=>r^(n+4)*(2*((↑(n+2):ℝ)+1))) atTop (𝓝 0) := by
      apply squeeze_zero (fun n=>by positivity) _ hA4
      intro n
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast
      linarith
    simpa using (hA3.add hsmall).div_const ((1-r)^2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>gppwPSum_error hz n hθ) hEr

lemma gppwPSum_uniform_bound {z:ℂ} (hz:‖z‖<1):
    ∃ B:ℝ,0≤B ∧ ∀ N:ℕ,∀ θ∈Set.Icc 0 Real.pi,‖gppwPSum N z θ‖≤B := by
  have hr : ‖‖z‖‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have h1:=summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0:=summable_geometric_of_norm_lt_one hr
  have hsum : Summable (fun n:ℕ=>‖z‖^n*(2*((n:ℝ)+1))) := by
    convert ((h1.add h0).mul_left (2:ℝ)) using 1
    funext n
    simp only [pow_one]
    ring
  refine ⟨∑' n:ℕ,‖z‖^n*(2*((n:ℝ)+1)),tsum_nonneg (fun n=>by positivity),?_⟩
  intro N θ hθ
  unfold gppwPSum
  calc
    _ ≤ ∑ n∈range N,‖z^n*(gppwP n (Real.cos θ):ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈range N,‖z‖^n*(2*((n:ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (gppwP_bound n hθ) (by positivity)
    _ ≤ _ := hsum.sum_le_tsum _ (fun n hn=>by positivity)

lemma gppwSeries_integral_tendsto {p:ℝ} (hp:0<p) {z:ℂ} (hz:‖z‖<1):
    Tendsto (fun N:ℕ=>∫ θ in (0:ℝ)..Real.pi,‖gppwPSum (N+3) z θ‖^p*gppwWeight θ)
      atTop (𝓝 (∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent z θ‖^p*gppwWeight θ)) := by
  obtain ⟨B,hB,hbound⟩ := gppwPSum_uniform_bound hz
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>B^p)
  · exact Eventually.of_forall (fun N=>(((Real.continuous_rpow_const hp.le).comp ((gppwPSum_cont (N+3) z).norm)).mul gppwWeight_cont).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro N
    apply Eventually.of_forall
    intro θ hθ
    have hθ' : θ∈Set.Icc 0 Real.pi := by
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      exact ⟨hθ.1.le,hθ.2⟩
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (gppwWeight_nonneg _))]
    calc
      _ ≤ B^p*1 := mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hbound _ _ hθ') hp.le)
        (gppwWeight_le_one _) (gppwWeight_nonneg _) (Real.rpow_nonneg hB _)
      _ = _ := mul_one _
  · exact continuous_const.intervalIntegrable _ _
  · exact Eventually.of_forall (fun θ hθ=>by
      have hθ' : θ∈Set.Icc 0 Real.pi := by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
        exact ⟨hθ.1.le,hθ.2⟩
      exact (((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
        (gppwPSum_tendsto hz hθ').norm).mul_const (gppwWeight θ)))

lemma gppwSeriesLp_limit {p:ℝ} (hp:0<p) {z:ℂ} (hz:‖z‖<1):
    Tendsto (fun N:ℕ=>groupCoreLp p (gppwSeriesCoeffs (N+3) z)) atTop
      (𝓝 (((∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent z θ‖^p*gppwWeight θ)/gppwWeightMass)^(1/p))) := by
  simp_rw [gppwSeriesLp _ _ hp,gppwSeriesEval_angle]
  change Tendsto (fun N:ℕ=>( (∫ θ in (0:ℝ)..Real.pi,‖gppwPSum (N+3) z θ‖^p*gppwWeight θ)/gppwWeightMass)^(1/p)) _ _
  exact (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp
    ((gppwSeries_integral_tendsto hp hz).div_const gppwWeightMass)

#print axioms gppwSeriesLp_limit
end
end R407
