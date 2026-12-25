import R366.ThetaSimpleProduct
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology Interval
noncomputable section
set_option maxHeartbeats 1800000

lemma thetaTerm_integral_real (τ:ℂ) (k:ℤ):
    (∫ x in (0:ℝ)..1,thetaTerm τ (x:ℂ) k)=if k=0 then 1 else 0 := by
  by_cases hk:k=0
  · subst k
    simp [thetaTerm]
  · let a:=Complex.exp (Real.pi*I*τ*(k:ℂ)^2)
    let c:ℂ:=2*Real.pi*I*(k:ℂ)
    have hc:c≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have h1:Complex.exp c=1 := by
      dsimp[c]
      rw [show (2*Real.pi*I*(k:ℂ))=(k:ℂ)*(2*Real.pi*I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have he:(fun x:ℝ=>thetaTerm τ (x:ℂ) k)=fun x:ℝ=>a*Complex.exp (c*x):=by
      funext x
      unfold thetaTerm a c
      rw [Complex.exp_add]
    rw [he,intervalIntegral.integral_const_mul,integral_exp_mul_complex hc]
    rw [if_neg hk]
    simp [h1]

/-- Fourier constant coefficient exactly one; this proves theta cannot vanish identically. -/
theorem theta_real_average {τ:ℂ} (hτ:0<τ.im):
    (∫ x in (0:ℝ)..1,theta τ (x:ℂ))=1 := by
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  have hInt:∀ k:ℤ,Integrable (fun x:ℝ=>thetaTerm τ (x:ℂ) k) μ:=by
    intro k
    have hcont:Continuous (fun x:ℝ=>thetaTerm τ (x:ℂ) k):=by unfold thetaTerm;fun_prop
    exact hcont.integrableOn_Ioc
  have hsum:Summable (fun k:ℤ=>∫ x:ℝ,‖thetaTerm τ (x:ℂ) k‖ ∂μ) := by
    apply (theta_summable τ 0 hτ).norm.congr
    intro k
    have hN : (fun x:ℝ=>‖thetaTerm τ (x:ℂ) k‖)= fun _:ℝ=>‖thetaTerm τ 0 k‖:=by
      funext x
      rw [norm_thetaTerm,norm_thetaTerm]
      simp
    rw [hN,integral_const]
    simp [μ,Real.volume_Ioc]
  have H:= integral_tsum_of_summable_integral_norm hInt hsum
  change (∑' k:ℤ, ∫ x:ℝ,thetaTerm τ (x:ℂ) k ∂μ)=(∫ x:ℝ,theta τ (x:ℂ) ∂μ) at H
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  change (∫ x:ℝ,theta τ (x:ℂ) ∂μ)=1
  rw [←H]
  have hterm:∀ k:ℤ,(∫ x:ℝ,thetaTerm τ (x:ℂ) k ∂μ)=if k=0 then 1 else 0:=by
    intro k
    have Hk:=thetaTerm_integral_real τ k
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] at Hk
    exact Hk
  rw [tsum_congr hterm]
  simp

theorem theta_not_identically_zero {τ:ℂ} (hτ:0<τ.im):∃ w:ℂ,theta τ w≠0 := by
  by_contra! h
  have H:=theta_real_average hτ
  have h0:(fun x:ℝ=>theta τ (x:ℂ))=0:=funext (fun x=>h x)
  simp only [h0, Pi.zero_apply, intervalIntegral.integral_zero] at H
  change (∫ _x in (0:ℝ)..1,(0:ℂ))=1 at H
  simp at H

end
end R366
