import R411.ChanDeterministicReweight
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1300000

/-- Quantitative linearization of the finite multiplicative update,
using an actual crossing-degree cap B*b. -/
lemma chanGrowth_linearized (b ell : ℕ) (hb : 0<b) (B : ℝ) (hCap : (ell:ℝ)≤B*b) :
    (1+(b:ℝ)⁻¹)^ell-1≤Real.exp B*((ell:ℝ)/(b:ℝ)) := by
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  let r := 1+(b:ℝ)⁻¹
  have hr : 0≤r := by unfold r; positivity
  have hR (j : ℕ) (hj : j∈Finset.range ell) : r^j≤Real.exp B := by
    have H : r≤Real.exp ((b:ℝ)⁻¹) := by
      unfold r
      exact Real.add_one_le_exp _ |> (by simpa [add_comm] using ·)
    calc
      _≤(Real.exp ((b:ℝ)⁻¹))^j := pow_le_pow_left₀ hr H _
      _=Real.exp ((j:ℝ)*(b:ℝ)⁻¹) := by rw [Real.exp_nat_mul]
      _≤Real.exp B := by
        apply Real.exp_le_exp.mpr
        rw [← div_eq_mul_inv,div_le_iff₀ hb']
        have hj' : (j:ℝ)≤ell := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact hj'.trans hCap
  change r^ell-1≤_
  rw [← geom_sum_mul]
  have hS : (∑ j∈Finset.range ell,r^j)≤(ell:ℝ)*Real.exp B := by
    exact (Finset.sum_le_sum hR).trans_eq (by simp [nsmul_eq_mul])
  have hDiff : r-1=(b:ℝ)⁻¹ := by unfold r; ring
  rw [hDiff]
  refine (mul_le_mul_of_nonneg_right hS (inv_nonneg.mpr hb'.le)).trans_eq ?_
  ring

/-- Crossing-mass upper bounds from the cutting lemma imply the exact
penalty-cancelling interface. A ceiling choice of k consumes the
lower-dimensional term; no random order of parents is required. -/
theorem chanConflict_to_penalty {H : Type} [Fintype H] (b k : ℕ) (hb : 0<b)
    (w : H→ℝ) (hw : ∀ h,0≤w h) (hit : H→Bool) (ell : H→ℕ)
    (B A D X : ℝ) (hA : 0≤A) (hD : 0≤D) (hX : 0≤X)
    (hCap : ∀ h,(ell h:ℝ)≤B*b)
    (hK : Real.exp B*D≤(k:ℝ)/(b:ℝ))
    (hC : (∑ h,w h*((ell h:ℝ)/(b:ℝ)))≤A*X+
      D*(∑ h,w h*(if hit h then 1 else 0))) :
    (∑ h,w h*((1+(b:ℝ)⁻¹)^ell h-1))≤
      (Real.exp B*A)*X+((1+(b:ℝ)⁻¹)^k-1)*(∑ h,w h*(if hit h then 1 else 0)) := by
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have hE : 0≤Real.exp B := (Real.exp_pos _).le
  have H : ∑ h,w h*((1+(b:ℝ)⁻¹)^ell h-1)≤
      ∑ h,Real.exp B*(w h*((ell h:ℝ)/(b:ℝ))) := by
    apply Finset.sum_le_sum
    intro h hh
    simpa only [← mul_assoc,mul_comm (w h) (Real.exp B)] using
      mul_le_mul_of_nonneg_left (chanGrowth_linearized b (ell h) hb B (hCap h)) (hw h)
  rw [← Finset.mul_sum] at H
  have hk : (k:ℝ)/(b:ℝ)≤(1+(b:ℝ)⁻¹)^k-1 := by
    have hh := one_add_mul_le_pow (show (-2:ℝ)≤(b:ℝ)⁻¹ by linarith [inv_nonneg.mpr hb'.le]) k
    rw [← div_eq_mul_inv] at hh
    linarith
  have hSum : 0≤∑ h,w h*(if hit h then 1 else 0) :=
    Finset.sum_nonneg (fun h _=>mul_nonneg (hw h) (by split_ifs <;> norm_num))
  refine H.trans ((mul_le_mul_of_nonneg_left hC hE).trans ?_)
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (hK.trans hk) hSum) _

end
end R411
