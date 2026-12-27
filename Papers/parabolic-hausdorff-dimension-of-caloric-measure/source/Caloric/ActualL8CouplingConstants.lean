import Caloric.ActualRenewalResidualAtTime
import Caloric.ActualGeometricSubkernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! Literal scalar integrations in Lemma8 after the true law bounds.
The 2/3 initial residual moment and geometric 1/6 later count give
b₁; the actual h^{-1/2} receiver and source release density 2 give b₂.
The scalar comparison alone is not a claim that either physical
coupling has yet been completed. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory intervalIntegral

lemma actual_residual_sqrt_integral : (∫h in Ioo (0:ℝ) 1,√h)=(2/3:ℝ) := by
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc : (Ioo (0:ℝ) 1:Set ℝ)=ᵐ[volume] Ioc 0 1),
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simp_rw [sqrt_eq_rpow]
  rw [integral_rpow (r:=1/2) (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]

lemma actual_inverse_sqrt_integral : (∫h in Ioo (0:ℝ) 1,h^(-1/2:ℝ))=2 := by
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc : (Ioo (0:ℝ) 1:Set ℝ)=ᵐ[volume] Ioc 0 1),
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_rpow (r:=-1/2) (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]

lemma actual_L8_b1_strict_constant {G:ℝ}(hG:0<G):
    4*(2/3+1/6)/(27*√π*G)<2/(27*G) := by
  have hP:5/3<√π:=(lt_sqrt (by norm_num :0≤(5/3:ℝ))).2 (by linarith [Real.pi_gt_three])
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_pos (show 0<√π-5/3 by linarith) hG]

lemma actual_L8_gap_integral {b ξ:ℝ}(hb:0<b)(hξ:0≤ξ):
    (∫h in Ioo (0:ℝ) 1,256*ξ*(h^(-1/2:ℝ)+1/b))=256*ξ*(2+1/b) := by
  have hR:IntervalIntegrable (fun h:ℝ=>h^(-1/2:ℝ)) volume 0 1:=
    intervalIntegrable_rpow' (by norm_num :(-1:ℝ)< -1/2)
  have hI:IntegrableOn (fun h:ℝ=>h^(-1/2:ℝ)) (Ioo 0 1):=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hR
  have hC:IntegrableOn (fun _:ℝ=>(1/b:ℝ)) (Ioo 0 1):=
    integrable_const _
  rw [MeasureTheory.integral_const_mul,integral_add hI hC,actual_inverse_sqrt_integral]
  have he:(∫_h in Ioo (0:ℝ) 1,(1/b:ℝ))=1/b:=by
    rw [MeasureTheory.integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo]
    norm_num [smul_eq_mul]
  rw [he]

lemma actual_L8_b2_margin {b ξ:ℝ}(hb:0<b)(hξ:0≤ξ):
    (2:ℝ)*(2/27)*(256*ξ*(2+1/b))≤2048*ξ/26*(2+1/b) := by
  have hR:0≤ξ*(2+1/b):=by positivity
  nlinarith [mul_nonneg hR (show 0≤2048/26-1024/27 by norm_num)]

end Caloric.Actual
