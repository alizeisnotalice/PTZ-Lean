import Gilbert.LocalFamily
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
/-- Scalar increment paying for the Gram entry of two differently scaled edges. -/
theorem increment_two_powers {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) {t : ℝ} (ht : 0 ≤ t) :
    (1+t)^s - 1 - t^s ≤ s*t := by
  let f (x : ℝ) := (1+x)^s - x^s - s*x
  have der (x : ℝ) : HasDerivAt f (s*((1+x)^(s-1)-x^(s-1)-1)) x := by
    have h₁ := ((hasDerivAt_id x).const_add 1).rpow_const (p:=s) (Or.inr hs)
    have h₂ := Real.hasDerivAt_rpow_const (x:=x) (p:=s) (Or.inr hs)
    have h₃ := (hasDerivAt_id x).const_mul s
    convert (h₁.sub h₂).sub h₃ using 1; simp [f]; ring
  have mono : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun x _ => (der x).continuousAt.continuousWithinAt)
        (fun x _ => (der x).hasDerivWithinAt)
    intro x hx
    have hx' : 0≤x := interior_subset hx
    have ha := Real.rpow_add_le_add_rpow (a:=1) (b:=x) zero_le_one hx' (p:=s-1) (by linarith) (by linarith)
    simp only [Real.one_rpow] at ha
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hh := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hs0 : s≠0 := by linarith
  simp only [f,add_zero,Real.one_rpow,Real.zero_rpow hs0,mul_zero,sub_zero] at hh
  linarith

theorem pair_angle {d : ℕ} (u v : Space d) (hu : ‖u‖=1) (hv : ‖v‖=1)
    {t p : ℝ} (ht : 0<t) (hp : 1/2<p) (hp' : p<1)
    (test : ‖u + t^p • v‖ ≤ (1+t)^p) : ⟪u,v⟫ ≤ p*t^(1-p) := by
  have hq : (0:ℝ)≤t^p := Real.rpow_nonneg ht.le _
  have hs := mul_self_le_mul_self (norm_nonneg _) test
  have eig (x : ℝ) (hx : 0≤x) : (x^p)^2 = x^(2*p) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]; norm_num; congr 1; ring
  change ‖u+t^p • v‖ * ‖u+t^p • v‖ ≤ (1+t)^p*(1+t)^p at hs
  rw [← sq,← sq,norm_add_sq_real,hu,norm_smul,hv,Real.norm_eq_abs,abs_of_nonneg hq,
      mul_one,one_pow,real_inner_smul_right,eig t ht.le,eig (1+t) (by linarith)] at hs
  have inc := increment_two_powers (s:=2*p) (by linarith) (by linarith) ht.le
  have mul : t^(1-p)*t^p = t := by rw [←Real.rpow_add ht,sub_add_cancel,Real.rpow_one]
  apply (mul_le_mul_right (Real.rpow_pos_of_pos ht p)).mp
  nlinarith [show p*t^(1-p)*t^p = p*t by rw [mul_assoc,mul]]
theorem weighted_pair_angle {d : ℕ} (u v : Space d) (hu : ‖u‖=1) (hv : ‖v‖=1)
    {a b p : ℝ} (ha : 0<a) (hb : 0<b) (hp : 1/2<p) (hp' : p<1)
    (test : ‖a^p • u+b^p • v‖ ≤ (a+b)^p) : ⟪u,v⟫ ≤ p*(b/a)^(1-p) := by
  apply pair_angle u v hu hv (div_pos hb ha) hp hp'
  have hpA := Real.rpow_pos_of_pos ha p
  apply (mul_le_mul_left hpA).mp
  rw [←abs_of_pos hpA,←Real.norm_eq_abs,←norm_smul,smul_add,smul_smul,Real.div_rpow hb.le ha.le]
  rw [show a^p * (b^p / a^p) = b^p by field_simp]
  convert test using 1
  rw [Real.norm_eq_abs, abs_of_pos hpA,←Real.mul_rpow ha.le (by positivity : (0:ℝ)≤1+b/a)]
  congr 1; field_simp
end GS
