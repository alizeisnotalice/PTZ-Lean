import Directional.LineMajorant
import Directional.RatioRectOperator
namespace Directional
open MeasureTheory Set Filter Real Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2300000
variable {n:ℕ}
def majorantBetaConv:ℝ→ℂ:=shiftConvolution volume (majorantBeta:ℝ→ℂ) id majorantBeta
lemma majorantBetaConv_integrable:Integrable majorantBetaConv:=
  shiftConvolution_integrable _ majorantBeta.continuous.measurable majorantBeta.integrable measurable_id majorantBeta.continuous.measurable majorantBeta.integrable
lemma majorantBetaConv_continuous:Continuous majorantBetaConv:=by
  apply shiftConvolution_continuous _ majorantBeta.integrable measurable_id majorantBeta.continuous (M:=1)
  intro x
  change ‖(majorantBump x:ℂ)‖≤1
  simpa [Real.norm_eq_abs,abs_of_nonneg majorantBump.nonneg] using majorantBump.le_one (x:=x)
lemma majorantBetaConv_fourier (x:ℝ):𝓕 majorantBetaConv x=(majorantK x)^2:=by
  unfold majorantBetaConv
  rw [actual_shiftConvolution_fourier _ majorantBeta.continuous.measurable majorantBeta.integrable measurable_id majorantBeta.continuous.measurable majorantBeta.integrable]
  rw [majorantK_fourier,pow_two]
  congr 1
  rw [shiftMultiplier,Real.fourierIntegral_eq']
  simp only [id_eq,smul_eq_mul,mul_comm]
lemma majorantBetaConv_zero {x:ℝ}(hx:1/8≤|x|):majorantBetaConv x=0:=by
  unfold majorantBetaConv shiftConvolution
  have h:∀y:ℝ,majorantBeta y*majorantBeta (x-y)=0:=by
    intro y
    by_cases hy:1/16≤|y|
    · change (majorantBump y:ℂ)*majorantBeta (x-y)=0
      rw [majorantBump.zero_of_le_dist (by simpa [majorantBump,Real.dist_eq] using hy),Complex.ofReal_zero,zero_mul]
    have hxy:1/16≤|x-y|:=by
      have h:=abs_add_le (x-y) y
      rw [sub_add_cancel] at h
      linarith [lt_of_not_ge hy]
    change majorantBeta y*(majorantBump (x-y):ℂ)=0
    rw [majorantBump.zero_of_le_dist (by simpa [majorantBump,Real.dist_eq] using hxy),Complex.ofReal_zero,mul_zero]
  simp_rw [id_eq,h]
  simp
lemma lineMajorant_fourier_compact {x:ℝ}(hx:1/8≤|x|):𝓕 (lineMajorant:ℝ→ℂ) x=0:=by
  have hK:Integrable (𝓕 majorantBetaConv):=by
    rw [funext majorantBetaConv_fourier]
    obtain ⟨M,hM,hB⟩:=majorantK.decay 0 0
    have H:Integrable (fun x=>majorantK x*majorantK x):=
      majorantK.integrable.bdd_mul majorantK.continuous.aestronglyMeasurable ⟨M,fun x=>by simpa using hB x⟩
    simpa [pow_two] using H
  have hI:=majorantBetaConv_continuous.fourier_inversion majorantBetaConv_integrable hK
  have hEq: (lineMajorant:ℝ→ℂ)=fun x=>((2/majorantMass:ℝ)^2:ℂ)*𝓕 majorantBetaConv x:=by
    funext x
    rw [lineMajorant_apply,majorantBetaConv_fourier]
  rw [hEq,Real.fourierIntegral_eq']
  simp_rw [smul_eq_mul,mul_left_comm _ ((2/majorantMass:ℝ)^2:ℂ),integral_const_mul]
  have hQ: (∫v:ℝ,cexp (↑(-2*π*⟪v,x⟫)*I)*𝓕 majorantBetaConv v)=𝓕 (𝓕 majorantBetaConv) x:=by
    rw [Real.fourierIntegral_eq']
    rfl
  rw [hQ,←neg_neg x,←Real.fourierIntegralInv_eq_fourierIntegral_neg,hI,majorantBetaConv_zero (by simpa only [abs_neg] using hx),mul_zero]
lemma lineMajorant_symbol (r:PosRadius)(u:DSpace n)(ξ:DSpace n):
    shiftMultiplier volume (lineMajorant:ℝ→ℂ) (fun s=> (r.val*s)•u) ξ=
      𝓕 (lineMajorant:ℝ→ℂ) (r.val*⟪u,ξ⟫):=by
  rw [shiftMultiplier,Real.fourierIntegral_eq']
  apply integral_congr_ae
  filter_upwards with s
  rw [smul_eq_mul,real_inner_smul_left]
  simp only [RCLike.inner_apply,conj_trivial]
  rw [mul_comm (lineMajorant s)]
  congr 2
  ring
end
end Directional
