import R210.ActualArcCount
namespace R210.Actual
open Set Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Quantitative tube around the true upper arc, in coordinates suitable
for a common-block affine normalization of fine packets. -/
theorem actual_arc_packet_geometry {δ h D C c L:ℝ}
    (hδ:0<δ) (hδ1:δ≤1) (hh:0<h) (hhδ:h≤δ) (hD:0<D) (hHD:h*D≤δ)
    (hC:0≤C) (hc:0<c) (hL:0≤L)
    {t t0 slope x y:ℝ} (ht:|t|≤1) (hx:|x|≤1) (hy:0≤y)
    (hY:c≤R210.upperArc t)
    (hArc:|x^2+y^2-1|≤C*δ^2)
    (hX:|x-t|≤h)
    (hSlope:|slope+t/R210.upperArc t|≤L*D*δ):
    |y-R210.upperArc t-slope*(x-t)|≤
      ((C+1+((C+2)/c)^2)/(2*c)+L)*δ^2:=by
  let b:=R210.upperArc t
  have hB:b^2=1-t^2:=Real.sq_sqrt (by nlinarith [sq_abs t,abs_nonneg t])
  have hb:0<b:=hc.trans_le hY
  have hA:|x^2-t^2|≤2*h:=by
    rw [show x^2-t^2=(x-t)*(x+t) by ring,abs_mul]
    have H:|x+t|≤2:=(abs_add _ _).trans (by linarith)
    exact (mul_le_mul hX H (abs_nonneg _) hh.le).trans_eq (by ring)
  have hY2:|y^2-b^2|≤C*δ^2+2*h:=by
    rw [show y^2-b^2=(x^2+y^2-1)-(x^2-t^2) by linarith [hB]]
    exact (abs_sub _ _).trans (by linarith)
  have hY1:|y-b|≤((C+2)/c)*δ:=by
    rw [show y^2-b^2=(y-b)*(y+b) by ring,abs_mul,abs_of_nonneg (by linarith:0≤y+b)] at hY2
    have H:|y-b| * c≤|y-b| * (y+b):=mul_le_mul_of_nonneg_left (by linarith [hY]) (abs_nonneg _)
    have H':C*δ^2+2*h≤(C+2)*δ:=by
      have HH:=mul_nonneg hC (mul_nonneg hδ.le (sub_nonneg.mpr hδ1))
      nlinarith
    apply le_of_mul_le_mul_right (a:=c) _ hc
    calc
      _≤(C+2)*δ:=(H.trans hY2).trans H'
      _=_:=by field_simp [hc.ne'] <;> ring
  have hX2:(x-t)^2≤δ^2:=by
    have H:=pow_le_pow_left₀ (abs_nonneg _) (hX.trans hhδ) 2
    rwa [sq_abs] at H
  have hYsq:(y-b)^2≤((C+2)/c)^2*δ^2:=by
    have H:=pow_le_pow_left₀ (abs_nonneg _) hY1 2
    rwa [sq_abs,mul_pow] at H
  have R:2*b*(y-b+(t/b)*(x-t))=(x^2+y^2-1)-(x-t)^2-(y-b)^2:=by
    field_simp [hb.ne'];linear_combination -b*hB
  have hR:|y-b+(t/b)*(x-t)|≤((C+1+((C+2)/c)^2)/(2*c))*δ^2:=by
    have H:=abs_sub ((x^2+y^2-1)-(x-t)^2) ((y-b)^2)
    have H':|2*b*(y-b+(t/b)*(x-t))|≤(C+1+((C+2)/c)^2)*δ^2:=by
      rw [R]
      refine H.trans ?_
      rw [abs_of_nonneg (sq_nonneg (y-b))]
      have H0:=abs_sub (x^2+y^2-1) ((x-t)^2)
      rw [abs_of_nonneg (sq_nonneg (x-t))] at H0
      nlinarith
    rw [abs_mul,abs_of_nonneg (by positivity:0≤2*b)] at H'
    have H0:=mul_le_mul_of_nonneg_right (show 2*c≤2*b by linarith) (abs_nonneg (y-b+(t/b)*(x-t)))
    have HT:=H0.trans H'
    apply le_of_mul_le_mul_left (a:=2*c) _ (by positivity)
    calc
      _≤_ :=HT
      _=_:=by field_simp [hc.ne'] <;> ring
  have hS:|(slope+t/b)*(x-t)|≤L*δ^2:=by
    rw [abs_mul]
    have H:=mul_le_mul hSlope hX (abs_nonneg _) (by positivity)
    have H2:=mul_le_mul_of_nonneg_left hHD (mul_nonneg hL hδ.le)
    nlinarith
  change |y-b-slope*(x-t)|≤_
  rw [show y-b-slope*(x-t)=(y-b+(t/b)*(x-t))-(slope+t/b)*(x-t) by ring]
  exact (abs_sub _ _).trans (by nlinarith)

end
end R210.Actual
