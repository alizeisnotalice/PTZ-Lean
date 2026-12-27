import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Caloric.Actual
open Real
/-- Absorption of the square-root error preserves the leading
coefficient of M/a exactly. -/
theorem opening_loss_absorb {a M C X : ℝ} (ha : 1≤a)
    (hM : 0≤M) (hM1 : M≤1) (hC : 0≤C) (hX : 0≤X)
    (h : X≤M/a+C*√X/a+C/a^2) :
    X≤M/a+(C*√(2+2*C+C^2)+C)/(a*√a) := by
  have ha0 : 0<a := zero_lt_one.trans_le ha
  have hsqa : 0<√a := Real.sqrt_pos.2 ha0
  have hsqX := Real.sq_sqrt hX
  have hYoung : C*√X/a≤X/2+C^2/(2*a^2) := by
    have hh := sq_nonneg (√X-C/a)
    have h' : (√X-C/a)^2=X-2*C*√X/a+C^2/a^2 := by
      rw [sub_sq,hsqX]
      ring
    rw [h'] at hh
    have heq : C^2/(2*a^2)=(C^2/a^2)/2 := by ring
    rw [heq]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  let D := 2+2*C+C^2
  have hD : 0≤D := by unfold D;positivity
  have hMdiv : M/a≤1/a := div_le_div_of_nonneg_right hM1 ha0.le
  have hrough : X≤2/a+(2*C+C^2)/a^2 := by
    have heq : (2*C+C^2)/a^2=2*(C/a^2)+C^2/a^2 := by ring
    have heq2 : C^2/(2*a^2)=(C^2/a^2)/2 := by ring
    rw [heq2] at hYoung
    rw [heq]
    simp only [div_eq_mul_inv] at h hMdiv hYoung ⊢
    linarith only [h,hMdiv,hYoung]
  have hinv : (1:ℝ)/a^2≤1/a := by
    apply one_div_le_one_div_of_le ha0
    nlinarith
  have hcoef : 0≤2*C+C^2 := by positivity
  have hrough' : X≤D/a := by
    calc
      _ ≤ 2/a+(2*C+C^2)/a^2 := hrough
      _ ≤ 2/a+(2*C+C^2)/a := by
        have hh := mul_le_mul_of_nonneg_left hinv hcoef
        simpa only [div_eq_mul_inv,one_mul] using add_le_add_right hh (2/a)
      _ = _ := by unfold D;ring
  have hroot : √X≤√D/√a := by
    exact (Real.sqrt_le_sqrt hrough').trans_eq (Real.sqrt_div hD a)
  have hsqrtle : √a≤a := by nlinarith [Real.sq_sqrt ha0.le,Real.sqrt_nonneg a]
  have hterm : C*√X/a≤C*√D/(a*√a) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hC) ha0.le).trans_eq ?_
    field_simp [ha0.ne',hsqa.ne'] <;> ring
  have hterm' : C/a^2≤C/(a*√a) :=
    div_le_div_of_nonneg_left hC (mul_pos ha0 hsqa)
      (by nlinarith [mul_le_mul_of_nonneg_left hsqrtle ha0.le])
  calc
    X ≤ _ := h
    _ ≤ M/a+C*√D/(a*√a)+C/(a*√a) := by linarith
    _ = _ := by unfold D;ring

end Caloric.Actual
