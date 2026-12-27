import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Draft sharper elementary scalar step in the anchor Frostman
estimate: dispense with the logarithmic exponent a=log_B(B/2).
The same literal coefficient 6 follows from B≥16. -/
noncomputable section
namespace Caloric.Actual
open Real Set Filter

theorem anchor_scale_mass_six {B v : ℝ} (hB : 16≤B) (hv : 0<v)
    (hv1 : v≤1) (k : ℕ)
    (hlo : B⁻¹^(k+1)≤v) (hhi : v≤B⁻¹^k) :
    (v/(B⁻¹^(k+1))+2)*(2/B)^(k+1)≤6*v^(3/4:ℝ) := by
  have hB0 : 0<B := by linarith
  have hB1 : 1≤B := by linarith
  have hR : 0<B⁻¹^(k+1) := by positivity
  have hW : 1≤v/(B⁻¹^(k+1)) := (le_div_iff₀ hR).mpr (by simpa using hlo)
  have hW3 : v/(B⁻¹^(k+1))+2≤3*(v/(B⁻¹^(k+1))) := by linarith
  have hVfour : v^(1/4:ℝ)≤(1/2:ℝ)^k := by
    have hvPow := rpow_le_rpow (by positivity : 0≤v) hhi (by norm_num : (0:ℝ)≤1/4)
    have hbase : B⁻¹^(1/4:ℝ)≤1/2 := by
      have hinv : B⁻¹≤(16:ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hB
      have hh := rpow_le_rpow (by positivity : 0≤B⁻¹) hinv (by norm_num : (0:ℝ)≤1/4)
      refine hh.trans_eq ?_
      norm_num [show (16:ℝ)⁻¹=(1/2:ℝ)^4 by norm_num,←rpow_natCast,←rpow_mul]
    have he : (B⁻¹^k)^(1/4:ℝ)=(B⁻¹^(1/4:ℝ))^k := by
      rw [←rpow_natCast,←rpow_mul (by positivity : 0≤B⁻¹)]
      rw [←rpow_natCast,←rpow_mul (by positivity : 0≤B⁻¹)]
      congr 1
      ring
    rw [he] at hvPow
    exact hvPow.trans (pow_le_pow_left₀ (by positivity) hbase k)
  have hProd : (2:ℝ)^k*v^(1/4:ℝ)≤1 := by
    refine (mul_le_mul_of_nonneg_left hVfour (by positivity : 0≤(2:ℝ)^k)).trans_eq ?_
    rw [←mul_pow]
    norm_num
  have hVsplit : v=v^(3/4:ℝ)*v^(1/4:ℝ) := by
    rw [←rpow_add hv,show (3/4:ℝ)+1/4=1 by norm_num,rpow_one]
  calc
    _≤3*(v/(B⁻¹^(k+1)))*(2/B)^(k+1) :=
      mul_le_mul_of_nonneg_right hW3 (by positivity)
    _=6*((2:ℝ)^k*v) := by
      rw [div_pow,inv_pow]
      field_simp [hB0.ne'] <;> ring
    _=6*v^(3/4:ℝ)*((2:ℝ)^k*v^(1/4:ℝ)) := by
      conv_lhs => rw [hVsplit]
      ring
    _≤6*v^(3/4:ℝ)*1 := mul_le_mul_of_nonneg_left hProd (by positivity)
    _=_ := mul_one _

end Caloric.Actual
