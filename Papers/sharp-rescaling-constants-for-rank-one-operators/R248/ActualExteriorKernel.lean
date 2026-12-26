import R248.ActualClassicalKernel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The actual L² Riesz transform equals the ordinary classical kernel
integral almost everywhere off any closed support with positive margin.
This is not a principal-value theorem on the support. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def rieszConstant (d:ℕ):ℝ:=Real.Gamma (((d:ℝ)+1)/2)/Real.pi^(((d:ℝ)+1)/2)

theorem rieszConstant_pos (d:ℕ):0<rieszConstant d:=by unfold rieszConstant;positivity

theorem classicalKernel_measurable {d:ℕ} (j:Fin d):Measurable (classicalKernel j):=by
  apply Complex.measurable_ofReal.comp
  exact (measurable_const.mul ((EuclideanSpace.proj j : Space d→L[ℝ] ℝ).measurable)).div
    (continuous_norm.measurable.pow_const (d+1))

theorem classicalKernel_norm_bound {d:ℕ} (j:Fin d) (x:Space d) (hx:x≠0):
    ‖classicalKernel j x‖ ≤ rieszConstant d / ‖x‖^d:=by
  have hn:0<‖x‖:=norm_pos_iff.mpr hx
  unfold classicalKernel
  change ‖((rieszConstant d*x j/‖x‖^(d+1):ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_pos (rieszConstant_pos d),abs_of_nonneg (pow_nonneg (norm_nonneg x) _)]
  have H:|x j|≤‖x‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  calc
    _≤rieszConstant d*‖x‖/‖x‖^(d+1):= div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left H (rieszConstant_pos d).le) (pow_nonneg (norm_nonneg x) _)
    _=_:=by rw [pow_succ];field_simp [hn.ne'];ring

theorem classicalKernel_far_norm {d:ℕ} (j:Fin d) (x:Space d) {δ:ℝ} (hδ:0<δ) (h:δ≤‖x‖):
    ‖classicalKernel j x‖ ≤ rieszConstant d / δ^d:=by
  have hx:x≠0:=norm_pos_iff.mp (lt_of_lt_of_le hδ h)
  exact (classicalKernel_norm_bound j x hx).trans
    (div_le_div_of_nonneg_left (rieszConstant_pos d).le (pow_pos hδ _) (pow_le_pow_left₀ hδ.le h _))

theorem convolution_commute_source {d:ℕ} (k f:Space d→ℂ) (x:Space d):
    convolution k f x=∫ y,k (x-y)*f y:=by
  unfold convolution
  have H:=integral_sub_left_eq_self (fun y:Space d=>k (x-y)*f y) volume x
  simpa only [sub_sub_cancel] using H

theorem physical_clock_pointwise_tendsto {d:ℕ} (j:Fin d) {f:Space d→ℂ}
    (hf:Integrable f) (hfM:Measurable f) (x:Space d) {δ:ℝ} (hδ:0<δ)
    (hsep:∀ y,f y≠0→δ≤‖x-y‖):
    Tendsto (fun (n:ℕ)=>convolution (truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1)) f x)
      atTop (𝓝 (convolution (classicalKernel j) f x)):=by
  simp_rw [convolution_commute_source]
  refine tendsto_integral_of_dominated_convergence (fun y=>rieszConstant d / δ^d*‖f y‖)
    (fun n=>((truncatedKernel_measurable j _ _).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hfM.aestronglyMeasurable)
    (hf.norm.const_mul _) ?_ ?_
  · intro n
    filter_upwards with y
    by_cases hy:f y=0
    · simp [hy]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hxy:x-y≠0:=norm_pos_iff.mp (lt_of_lt_of_le hδ (hsep y hy))
      exact (truncatedKernel_norm_le_classical j (by positivity) (x-y) hxy).trans
        (classicalKernel_far_norm j (x-y) hδ (hsep y hy))
  · filter_upwards with y
    by_cases hy:f y=0
    · simp [hy]
    · exact (truncatedKernel_tendsto_classical j (x-y) (norm_pos_iff.mp (lt_of_lt_of_le hδ (hsep y hy)))).mul tendsto_const_nhds

theorem riesz_ae_classical_off_support {d:ℕ} (j:Fin d) {f:Space d→ℂ} (hf:Integrable f)
    (hfM:Measurable f) (hf2:MemLp f 2 volume):
    ∀ᵐ x ∂(volume:Measure (Space d)), (∃ δ:ℝ,0<δ ∧ ∀ y,f y≠0→δ≤‖x-y‖) →
      riesz j (hf2.toLp f) x=convolution (classicalKernel j) f x:=by
  let F:=hf2.toLp f
  have H:=tendstoInMeasure_of_tendsto_Lp (clockTruncatedRiesz_tendsto j F)
  obtain ⟨ns,hns,hAE⟩:=H.exists_seq_tendsto_ae
  have hConv:∀ n,clockTruncatedRiesz j n F =ᵐ[volume]
      convolution (truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1)) f:=by
    intro n
    obtain ⟨hconv, he⟩:=physical_clockTruncatedRiesz j n hf hfM hf2
    rw [←he]
    exact hconv.coeFn_toLp
  have hall:∀ᵐ x ∂(volume:Measure (Space d)), ∀ n,clockTruncatedRiesz j n F x=
      convolution (truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1)) f x:=by
    rw [ae_all_iff];exact hConv
  filter_upwards [hAE,hall] with x hx hEq
  rintro ⟨δ,hδ,hs⟩
  have hH:= (physical_clock_pointwise_tendsto j hf hfM x hδ hs).comp hns.tendsto_atTop
  change Tendsto (fun n=>convolution (truncatedKernel j (1/((ns n:ℝ)+1)) ((ns n:ℝ)+1)) f x)
    atTop (𝓝 (convolution (classicalKernel j) f x)) at hH
  simp_rw [←hEq] at hH
  exact tendsto_nhds_unique hx hH

end
end R248.Actual
