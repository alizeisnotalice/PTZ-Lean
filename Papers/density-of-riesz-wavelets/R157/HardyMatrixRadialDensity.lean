import R157.HardyMatrixHurwitz
import Mathlib.Analysis.Normed.Group.Tannery
namespace R157
open Set Filter Metric Finset Function
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {m n:ℕ}

def hardyMatrixShrink (P:HardyMatrixData m n)(r:ℝ)(hr:0 ≤ r)(hr1:r ≤ 1):HardyMatrixData m n where
  coeff j:=(r:ℂ)^j•P.coeff j
  H2:=by
    apply Summable.of_nonneg_of_le (fun j=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (fun j=>?_ ) P.H2
    apply Finset.sum_le_sum
    intro β hβ
    rw [ContinuousLinearMap.smul_apply,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pow_nonneg hr _) (pow_le_one₀ hr hr1))
lemma hardyMatrixShrink_coeff (P:HardyMatrixData m n)(r:ℝ)(hr:0 ≤ r)(hr1:r ≤ 1)(j:ℕ):
    (hardyMatrixShrink P r hr hr1).coeff j=(r:ℂ)^j•P.coeff j:=rfl
lemma hardyMatrixShrink_symbol (P:HardyMatrixData m n){r:ℝ}(hr:0 ≤ r)(hr1:r ≤ 1)(z:ℂ):
    hardySymbol (hardyMatrixShrink P r hr hr1).coeff z=hardySymbol P.coeff ((r:ℂ)*z):=by
  unfold hardySymbol
  apply tsum_congr
  intro j
  rw [hardyMatrixShrink_coeff,smul_smul,mul_pow,mul_comm]
lemma hardyMatrixShrink_abs (P:HardyMatrixData m n){r:ℝ}(hr:0 ≤ r)(hr1:r<1):
    Summable (fun j=>‖(hardyMatrixShrink P r hr hr1.le).coeff j‖):=by
  simpa [hardyMatrixShrink_coeff,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_comm]
    using hardyMatrix_radial_abs P hr hr1

theorem hardyMatrixShrink_coeff_tendsto (P:HardyMatrixData m n):
    Tendsto (fun j=>hardyDataToLp (hardyMatrixShrink P (hardyNearOne j) (hardyNearOne_pos j).le (hardyNearOne_lt j).le))
      atTop (𝓝 (hardyDataToLp P)):=by
  let a:=hardyDataToLp P
  let F:=fun j=>hardyDataToLp (hardyMatrixShrink P (hardyNearOne j) (hardyNearOne_pos j).le (hardyNearOne_lt j).le)
  let g:=fun j (v:ℕ×Fin n)=>‖(F j-a) v‖^2
  have hS:Summable (fun v:ℕ×Fin n=>‖a v‖^2):=by
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp a).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hLim:∀v:ℕ×Fin n,Tendsto (fun j=>g j v) atTop (𝓝 (0:ℝ)):=by
    intro v
    rcases v with ⟨j,β⟩
    have hC:Continuous (fun r:ℝ=>‖(r:ℂ)^j•a (j,β)-a (j,β)‖^2):=by fun_prop
    simpa [g,F,a,hardyDataToLp_apply,hardyMatrixShrink_coeff,ContinuousLinearMap.smul_apply,
      lp.coeFn_sub,Pi.sub_apply,Function.comp_def] using hC.continuousAt.tendsto.comp hardyNearOne_tendsto
  have hBound:∀ᶠj in atTop,∀v:ℕ×Fin n,‖g j v‖ ≤ 4*‖a v‖^2:=by
    filter_upwards [] with j v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖((hardyNearOne j:ℝ):ℂ)^v.1•a v-a v‖^2 ≤ _
    have hN:‖((hardyNearOne j:ℝ):ℂ)^v.1•a v‖ ≤ ‖a v‖:=by
      rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hardyNearOne_pos j).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hardyNearOne_pos j).le (hardyNearOne_lt j).le)
    have H:‖((hardyNearOne j:ℝ):ℂ)^v.1•a v-a v‖ ≤ 2*‖a v‖:=
      (norm_sub_le _ _).trans (by linarith)
    nlinarith [norm_nonneg (((hardyNearOne j:ℝ):ℂ)^v.1•a v-a v)]
  have hT:=tendsto_tsum_of_dominated_convergence (Summable.mul_left 4 hS) hLim hBound
  simp only [tsum_zero] at hT
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hT.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with j hj
  rw [dist_eq_norm]
  have H:‖F j-a‖^2=∑'v,g j v:=lp_square_norm _
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (H ▸ hj)

def hardyMatrixTrunc (P:HardyMatrixData m n)(N:ℕ):HardyMatrixData m n where
  coeff j:=if j<N then P.coeff j else 0
  H2:=by
    apply Summable.of_nonneg_of_le (fun _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (fun j=>?_ ) P.H2
    by_cases h:j<N
    · simp [h]
    · simpa [h] using Finset.sum_nonneg (fun β _=>sq_nonneg (‖P.coeff j (channelBasis n β)‖))
lemma hardyMatrixTrunc_coeff (P:HardyMatrixData m n)(N j:ℕ):
    (hardyMatrixTrunc P N).coeff j=if j<N then P.coeff j else 0:=rfl
lemma hardyMatrixTrunc_symbol (P:HardyMatrixData m n)(N:ℕ)(z:ℂ):
    hardySymbol (hardyMatrixTrunc P N).coeff z=∑j∈Finset.range N,z^j•P.coeff j:=by
  unfold hardySymbol
  rw [tsum_eq_sum (s:=Finset.range N)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hardyMatrixTrunc_coeff,if_pos (Finset.mem_range.mp hj)]
  · intro j hj
    rw [hardyMatrixTrunc_coeff,if_neg (by simpa [Finset.mem_range] using hj),smul_zero]

theorem hardyMatrixTrunc_coeff_tendsto (P:HardyMatrixData m n):
    Tendsto (fun N=>hardyDataToLp (hardyMatrixTrunc P N)) atTop (𝓝 (hardyDataToLp P)):=by
  let a:=hardyDataToLp P
  let F:=fun N=>hardyDataToLp (hardyMatrixTrunc P N)
  let g:=fun N (v:ℕ×Fin n)=>‖(F N-a) v‖^2
  have hS:Summable (fun v:ℕ×Fin n=>‖a v‖^2):=by
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp a).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hLim:∀v:ℕ×Fin n,Tendsto (fun N=>g N v) atTop (𝓝 (0:ℝ)):=by
    intro v
    rcases v with ⟨j,β⟩
    have hZ:(fun N=>g N (j,β)) =ᶠ[atTop] (fun _=>0):=by
      filter_upwards [eventually_ge_atTop (j+1)] with N hN
      have hv:j<N:=by omega
      change ‖(if j<N then P.coeff j else 0) (channelBasis n β)-P.coeff j (channelBasis n β)‖^2=0
      simp [hv]
    exact tendsto_const_nhds.congr' hZ.symm
  have hBound:∀ᶠN in atTop,∀v:ℕ×Fin n,‖g N v‖ ≤ ‖a v‖^2:=by
    filter_upwards [] with N v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases v with ⟨j,β⟩
    change ‖(if j<N then P.coeff j else 0) (channelBasis n β)-P.coeff j (channelBasis n β)‖^2≤‖P.coeff j (channelBasis n β)‖^2
    by_cases hv:j<N
    · simp [hv,sq_nonneg]
    · simp [hv]
  have hT:=tendsto_tsum_of_dominated_convergence hS hLim hBound
  simp only [tsum_zero] at hT
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hT.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with N hN
  rw [dist_eq_norm]
  have H:‖F N-a‖^2=∑'v,g N v:=lp_square_norm _
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (H ▸ hN)

/-- True uniform polynomial convergence after radial shrinking,
on the entire closed unit disk. -/
theorem hardyMatrixShrinkTrunc_uniform (P:HardyMatrixData m n){r:ℝ}(hr:0 ≤ r)(hr1:r<1):
    TendstoUniformlyOn (fun N z=>hardySymbol (hardyMatrixTrunc (hardyMatrixShrink P r hr hr1.le) N).coeff z)
      (hardySymbol (hardyMatrixShrink P r hr hr1.le).coeff) atTop (closedBall (0:ℂ) 1):=by
  let b:=hardyMatrixShrink P r hr hr1.le
  have H:=hardyMatrixShrink_abs P hr hr1
  simp_rw [hardyMatrixTrunc_symbol]
  change TendstoUniformlyOn (fun N z=>∑j∈Finset.range N,z^j•b.coeff j) (fun z=>∑'j,z^j•b.coeff j) atTop (closedBall (0:ℂ) 1)
  apply tendstoUniformlyOn_tsum_nat H
  intro j z hz
  have hN:‖z‖ ≤ 1:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  rw [norm_smul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hN)
end
end R157
