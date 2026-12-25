import R366.HeatKernel
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology Interval ENNReal
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one

lemma int_translate_sq_bound (x:ℝ) (hx:|x|≤1/2) (k:ℤ):
    x^2/2+(k:ℝ)^2/8≤(x+k)^2 := by
  by_cases hk:k=0
  · subst k;norm_num;nlinarith
  · have hk1:1≤|(k:ℝ)| := by
      have H:1≤|k|:=Int.one_le_abs hk
      exact_mod_cast H
    have H1:|x|≤|x+(k:ℝ)|:=by
      have H2:|(k:ℝ)|≤|x+(k:ℝ)|+|x|:=by
        have H:= abs_sub_le (x+(k:ℝ)) 0 x
        rw [sub_zero,zero_sub,abs_neg] at H
        convert H using 2 <;> ring
      linarith
    have H2:|(k:ℝ)|/2≤|x+(k:ℝ)|:=by
      have H3:=abs_sub_abs_le_abs_sub (k:ℝ) (-x)
      rw [abs_neg,sub_neg_eq_add,add_comm] at H3
      linarith
    have hsq1:=mul_le_mul H1 H1 (abs_nonneg _) (abs_nonneg _)
    have hsq2:=mul_le_mul H2 H2 (by positivity) (abs_nonneg _)
    rw [←sq,←sq, sq_abs,sq_abs] at hsq1
    have hE: (|(k:ℝ)|/2)^2=(k:ℝ)^2/4:=by rw [div_pow,sq_abs];norm_num
    rw [←sq,←sq,hE,sq_abs] at hsq2
    linarith

def heatTailC : ℝ:=∑' k:ℤ,Real.exp (-(k:ℝ)^2/32)

lemma heatTail_summable:Summable (fun k:ℤ=>Real.exp (-(k:ℝ)^2/32)) := by
  have hp:0<1/(128*Real.pi^2):=by positivity
  apply (heatTerm_summable hp).congr
  intro k
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

lemma heatTail_pos:0<heatTailC:=by
  have H:=heatTail_summable.le_tsum (0:ℤ) (fun k _=>Real.exp_nonneg _)
  norm_num at H
  exact zero_lt_one.trans_le H

/-- Uniform all-centered-coordinate periodized heat bound, with actual
convergent sum over all integers. -/
theorem heat1_bound {t x:ℝ} (ht:0<t) (ht1:t≤1) (hx:|x|≤1/2):
    ‖heat1 t (x:UnitAddCircle)‖≤(heatTailC/Real.sqrt (4*Real.pi*t))*Real.exp (-x^2/(8*t)) := by
  let A:=Real.exp (-x^2/(8*t))/Real.sqrt (4*Real.pi*t)
  have hA:0≤A:=by dsimp[A];positivity
  have hterm:∀ k:ℤ,heatGaussian t (x+k)≤A*Real.exp (-(k:ℝ)^2/32):=by
    intro k
    unfold heatGaussian A
    rw [div_mul_eq_mul_div,←Real.exp_add]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    have H:=int_translate_sq_bound x hx k
    have hM:(k:ℝ)^2*t≤(k:ℝ)^2:=mul_le_of_le_one_right (by positivity) ht1
    apply (div_le_iff₀ (by positivity : 0<4*t)).mpr
    have hE:(-x^2/(8*t) + -(k:ℝ)^2/32)*(4*t)= -x^2/2-(k:ℝ)^2*t/8 := by field_simp [ne_of_gt ht];ring
    rw [hE]
    linarith
  have hS:Summable (fun k:ℤ=>heatGaussian t (x+k)) :=
    (heatTail_summable.mul_left A).of_nonneg_of_le (fun _=>by unfold heatGaussian;positivity) hterm
  rw [heat1_coe_eq_gaussian ht x,Complex.norm_real,Real.norm_of_nonneg (tsum_nonneg (fun _=>by unfold heatGaussian;positivity))]
  calc
    _≤∑' k:ℤ,A*Real.exp (-(k:ℝ)^2/32):=hS.tsum_le_tsum hterm (heatTail_summable.mul_left A)
    _= _:=by rw [tsum_mul_left];unfold heatTailC A;ring

end
end R366
