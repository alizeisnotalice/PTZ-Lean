import Gilbert.Centered
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
/-- Midpoint form of the concavity of the power function. -/
theorem two_power_jensen {x y q : ℝ} (hx : 0≤x) (hy : 0≤y) (hs : x+y=1) (hq : 0≤q) (hq' : q≤1) :
    x^q+y^q ≤ (2:ℝ)^(1-q) := by
  have bound (a : ℝ) (ha : 0≤a) : (2:ℝ)^q*a^q ≤ 1+q*(2*a-1) := by
    rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) ha]
    convert rpow_one_add_le_one_add_mul_self (s:=2*a-1) (by linarith) hq hq' using 1
    rw [show 1+(2*a-1)=2*a by ring]
  apply (mul_le_mul_left (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) q)).mp
  rw [mul_add,←Real.rpow_add (by norm_num : (0:ℝ)<2),show q+(1-q)=1 by ring,Real.rpow_one]
  nlinarith [bound x hx,bound y hy,show q*(2*x-1)+q*(2*y-1)=0 by calc
    _=2*q*((x+y)-1) := by ring
    _=0 := by rw [hs]; ring]

/-- A two-cell exact cap trial. The linear terms cancel between complementary
subsets; this cancellation is what remains uniform even when p approaches 1. -/
theorem complementary_cut {d : ℕ} (u Z : Space d) (unit : ‖u‖=1) {b p x y : ℝ}
    (hb : 0<b) (hp : 1/2<p) (hp' : p≤1) (hx : 0<x) (hy : 0<y) (hs : x+y=1)
    (left : ‖(b*x) • u + Z‖ ≤ b*x^p) (right : ‖(b*y) • u-Z‖ ≤ b*y^p) :
    4*‖Z‖^2 ≤ b^2*((2:ℝ)^(2*(1-p))-1) := by
  have part (w : Space d) (t : ℝ) (ht : 0<t) (H : ‖(b*t) • u+w‖ ≤ b*t^p) :
      2*b*⟪u,w⟫+‖w‖^2/t ≤ b^2*(t^(2*p-1)-t) := by
    have sqH := mul_self_le_mul_self (norm_nonneg _) H
    rw [←sq,←sq,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hb ht),unit,mul_one,real_inner_smul_left] at sqH
    have ep : t^(2*p-1)*t=(t^p)^2 := by
      rw [Real.rpow_sub_one ht.ne',div_mul_cancel₀ _ ht.ne',←Real.rpow_natCast,←Real.rpow_mul ht.le]; norm_num; congr 1; ring
    apply (mul_le_mul_right ht).mp
    rw [add_mul,div_mul_cancel₀ _ ht.ne']
    nlinarith [show b^2*(t^(2*p-1)-t)*t=b^2*((t^p)^2-t^2) by rw [mul_assoc,sub_mul,ep]; ring]
  have l := part Z x hx left
  have r := part (-Z) y hy (by simpa only [sub_eq_add_neg] using right)
  rw [inner_neg_right,norm_neg] at r
  have coeff : (4:ℝ) ≤ 1/x+1/y := by
    have four : 4*x*y ≤ 1 := by nlinarith [sq_nonneg (x-y),show (x+y)^2=1 by rw [hs];norm_num]
    apply (mul_le_mul_right (mul_pos hx hy)).mp
    have id : (1/x+1/y)*(x*y) = y+x := by field_simp
    rw [id]; linarith
  have j := two_power_jensen hx.le hy.le hs (q:=2*p-1) (by linarith) (by linarith)
  rw [show 1-(2*p-1)=2*(1-p) by ring] at j
  calc
    _ ≤ (1/x+1/y)*‖Z‖^2 := mul_le_mul_of_nonneg_right coeff (sq_nonneg _)
    _ = ‖Z‖^2/x+‖Z‖^2/y := by ring
    _ ≤ b^2*(x^(2*p-1)+y^(2*p-1)-1) := by
      linarith [show b^2*(x^(2*p-1)-x)+b^2*(y^(2*p-1)-y)=b^2*(x^(2*p-1)+y^(2*p-1)-1) by rw [←hs];ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg b)
end GS
