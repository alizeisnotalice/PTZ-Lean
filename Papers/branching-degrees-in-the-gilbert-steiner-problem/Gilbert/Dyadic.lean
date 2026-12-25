import Gilbert.Counting
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
def shellLabel (x : ℝ) : ℤ := ⌊Real.logb 2 x⌋
def shellScale (r : ℤ) : ℝ := (2:ℝ)^(r:ℝ)
def spacing (d : ℕ) (p : ℝ) : ℕ := 1+⌈Real.logb 2 (2*p*d)/(1-p)⌉₊
theorem spacing_pos (d : ℕ) (p : ℝ) : 0<spacing d p := by simp [spacing]
theorem shell_bounds {x : ℝ} (hx : 0<x) : shellScale (shellLabel x) ≤ x ∧ x ≤ 2*shellScale (shellLabel x) := by
  have A := Int.floor_le (Real.logb 2 x)
  have B := Int.lt_floor_add_one (Real.logb 2 x)
  constructor
  · exact (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hx).mp A
  · have g := ((Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) hx).mp B).le
    simpa only [shellScale,shellLabel,Real.rpow_add_one (by norm_num : (2:ℝ)≠0),mul_comm] using g

theorem residue_gap {i j : ℤ} {L : ℕ} (h : i<j) (hmod : i%(L:ℤ)=j%(L:ℤ)) :
    i+(L:ℤ)≤j := by
  by_cases hL : L=0
  · subst L; omega
  have hL' : (0:ℤ)<L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have div : i/(L:ℤ)<j/(L:ℤ) := by
    by_contra! h'
    have hu := mul_le_mul_of_nonneg_left h' hL'.le
    have a := Int.emod_add_ediv i L
    have b := Int.emod_add_ediv j L
    omega
  have hu := mul_le_mul_of_nonneg_left (show i/(L:ℤ)+1≤j/(L:ℤ) by omega) hL'.le
  rw [mul_add,mul_one] at hu
  have a := Int.emod_add_ediv i L
  have b := Int.emod_add_ediv j L
  omega

theorem scale_ratio {x y : ℝ} (hx : 0<x) (hy : 0<y) {L : ℕ}
    (gap : shellLabel x + (L:ℤ) ≤ shellLabel y) : x/y ≤ (2:ℝ)^(1-(L:ℝ)) := by
  have A := (shell_bounds hx).2
  have B := (shell_bounds hy).1
  have H : (shellLabel x:ℝ)+(L:ℝ)≤(shellLabel y:ℝ) := by exact_mod_cast gap
  apply (div_le_iff₀ hy).mpr
  calc
    x ≤ (2:ℝ)^((shellLabel x:ℝ)+1) := by simpa only [Real.rpow_add_one (by norm_num : (2:ℝ)≠0),shellScale,mul_comm] using A
    _ ≤ (2:ℝ)^((1-(L:ℝ))+(shellLabel y:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2:ℝ)^(1-(L:ℝ))*shellScale (shellLabel y) := Real.rpow_add (by norm_num) _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left B (by positivity)

theorem spacing_angle {p : ℝ} (hp : 1/2<p) (hp' : p<1) {d : ℕ} (hd : 0<d) :
    p*((2:ℝ)^(1-(spacing d p:ℝ)))^(1-p) ≤ 1/(2*(d:ℝ)) := by
  have D : (0:ℝ)<d := by exact_mod_cast hd
  have P : 0<p := by linarith
  have B : 0 < 2*p*(d:ℝ) := by positivity
  have h := Nat.le_ceil (Real.logb 2 (2*p*d)/(1-p))
  have div := (div_le_iff₀ (by linarith : 0<1-p)).mp h
  have exponent : (1-(spacing d p:ℝ))*(1-p) ≤ -Real.logb 2 (2*p*d) := by
    simp only [spacing,Nat.cast_add,Nat.cast_one]; linarith
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) exponent) P.le).trans
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_logb (by norm_num) (by norm_num) B]
  exact le_of_eq (by field_simp; ring)
end GS
