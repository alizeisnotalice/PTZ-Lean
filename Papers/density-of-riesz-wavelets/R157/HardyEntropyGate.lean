import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace R157
open MeasureTheory Set Real
noncomputable section
set_option maxHeartbeats 500000
variable {α:Type*}[MeasurableSpace α]{μ:Measure α}

/-- Exact probability-density Gibbs comparison derived by the basic
pointwise inequality log t ≤ t−1. This can be applied to smooth positive
radial Hardy densities, avoiding any inner/outer factorization. -/
theorem weighted_log_comparison (p w:α→ℝ)
    (hp:∀x,0<p x)(hw:∀x,0<w x)
    (hPI:Integrable p μ)(hWI:Integrable w μ)
    (hPL:Integrable (fun x=>w x*Real.log (p x)) μ)
    (hWL:Integrable (fun x=>w x*Real.log (w x)) μ)
    (hP:(∫ x,p x ∂μ) ≤ 1)(hW:(∫ x,w x ∂μ)=1):
    (∫ x,w x*Real.log (p x) ∂μ) ≤ ∫ x,w x*Real.log (w x) ∂μ:=by
  have hPoint:∀x,w x*Real.log (p x) ≤ w x*Real.log (w x)+(p x-w x):=by
    intro x
    have h:=mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hp x) (hw x))) (hw x).le
    rw [Real.log_div (hp x).ne' (hw x).ne',mul_sub,mul_sub,←mul_div_assoc,
      mul_comm (w x) (p x),mul_div_cancel_right₀ _ (hw x).ne',mul_one] at h
    linarith
  have hI:=integral_mono_ae hPL (hWL.add (hPI.sub hWI)) (Filter.Eventually.of_forall hPoint)
  change (∫ x,w x*Real.log (p x) ∂μ)≤∫ x,w x*Real.log (w x)+(p x-w x) ∂μ at hI
  have hAdd:=integral_add hWL (hPI.sub hWI)
  change (∫x,w x*Real.log (w x)+(p x-w x) ∂μ)=(∫x,w x*Real.log (w x) ∂μ)+(∫x,p x-w x ∂μ) at hAdd
  rw [hAdd,integral_sub hPI hWI,hW] at hI
  linarith

/-- The sharp scalar optimization of the cosine moment under the
weighted-log budget; valid for every positive coefficient c. -/
theorem log_moment_scalar_sharp {a m c B:ℝ}(ha:0<a)(hm:0<m)(hc:0<c)
    (hBudget:2*Real.log a+c*m ≤ B):
    a*m ≤ (2/c)*Real.exp (B/2-1):=by
  have hT:0<c*m/2:=by positivity
  have h:=Real.log_le_sub_one_of_pos hT
  rw [Real.log_div (mul_ne_zero hc.ne' hm.ne') (by norm_num),Real.log_mul hc.ne' hm.ne'] at h
  have hBound:Real.log (a*m) ≤ Real.log (2/c)+B/2-1:=by
    rw [Real.log_mul ha.ne' hm.ne',Real.log_div (by norm_num) hc.ne']
    linarith
  have hE:=Real.exp_le_exp.mpr hBound
  rw [Real.exp_log (mul_pos ha hm),show Real.log (2/c)+B/2-1=Real.log (2/c)+(B/2-1) by ring,
    Real.exp_add,Real.exp_log (div_pos (by norm_num) hc)] at hE
  exact hE

/-- Exact r=1 limit constant of the source scalar optimization,
after the actual W_r Fourier log moments have been evaluated. -/
lemma log_moment_endpoint_constant :
    (2:ℝ)*Real.exp ((1-Real.log 2)/2-1)=Real.sqrt (2/Real.exp 1):=by
  have hC:0<(2:ℝ)/Real.exp 1:=by positivity
  have hS:0 ≤ (2:ℝ)*Real.exp ((1-Real.log 2)/2-1):=by positivity
  apply le_antisymm
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hC.le,mul_pow,←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*((1-Real.log 2)/2-1)=-1-Real.log 2 by ring,
      Real.exp_sub,Real.exp_neg,Real.exp_log (by norm_num:0<(2:ℝ))]
    ring_nf <;> exact le_rfl
  · apply le_of_sq_le_sq _ hS
    rw [Real.sq_sqrt hC.le,mul_pow,←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*((1-Real.log 2)/2-1)=-1-Real.log 2 by ring,
      Real.exp_sub,Real.exp_neg,Real.exp_log (by norm_num:0<(2:ℝ))]
    ring_nf <;> exact le_rfl
end
end R157
