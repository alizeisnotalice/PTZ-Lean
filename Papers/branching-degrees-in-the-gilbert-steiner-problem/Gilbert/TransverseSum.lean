import Gilbert.Equiangular
noncomputable section
open scoped BigOperators
namespace GS.Levels
/-- A dimension-free dyadic Hardy kernel estimate. Real power constants retained. -/
theorem dyadic_sum_power {θ : ℝ} (θp : 0<θ) (n : ℕ) (x : ℝ) (xp : 0<x) :
    ((ladder n x).map (fun r => r^θ)).sum ≤ x^θ/(1-(1/2:ℝ)^θ) := by
  let h := (1/2:ℝ)^θ
  have h1 : h<1 := Real.rpow_lt_one (by norm_num) (by norm_num) θp
  have scale : (x/2)^θ=x^θ*h := by
    rw [show x/2=x*(1/2) by ring,Real.mul_rpow xp.le (by norm_num)]
  induction n generalizing x with
  | zero => exact div_nonneg (Real.rpow_nonneg xp.le _) (sub_nonneg.mpr h1.le)
  | succ n ih =>
    have prev := ih (x/2) (by positivity) (by rw [show x/2/2=x/2*(1/2) by ring,Real.mul_rpow (by positivity) (by norm_num)])
    change x^θ+_ ≤ _
    apply (add_le_add_left prev _).trans
    rw [scale]
    apply le_of_eq
    change x^θ+(x^θ*h)/(1-h)=x^θ/(1-h)
    field_simp [show 1-h≠0 by linarith]; ring

/-- Tail bound independent of how many scales are present or where the cutoff falls. -/
theorem dyadic_small {θ : ℝ} (θp : 0<θ) (n : ℕ) (x Y : ℝ) (xp : 0<x) (YP : 0<Y) :
    ((ladder n x).map (fun r => if r≤Y then r^θ else 0)).sum ≤ Y^θ/(1-(1/2:ℝ)^θ) := by
  have D : 0<1-(1/2:ℝ)^θ := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) θp)
  induction n generalizing x with
  | zero => exact div_nonneg (Real.rpow_nonneg YP.le _) D.le
  | succ n ih =>
    by_cases le : x≤Y
    · apply (sum_cmp _ _ (fun r => r^θ) (fun r hr => by
        split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (positive_levels _ (ladder_admissible _ _ xp).1 r hr).le _)).trans
      apply (dyadic_sum_power θp _ _ xp).trans
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow xp.le le θp.le) D.le
    · simp only [ladder,List.map_cons,List.sum_cons,if_neg le,zero_add]
      exact ih (x/2) (by positivity)

/-- Truncated inverse dyadic powers, for the large-mass side after splitting at Y/K. -/
theorem dyadic_large {θ : ℝ} (θp : 0<θ) (n : ℕ) (x Y : ℝ) (xp : 0<x) (YP : 0<Y) :
    ((ladder n x).map (fun r => if Y<r then r^(-θ) else 0)).sum ≤ Y^(-θ)/(1-(1/2:ℝ)^θ) := by
  let h := (1/2:ℝ)^θ
  have hp : 0<h := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : h<1 := Real.rpow_lt_one (by norm_num) (by norm_num) θp
  have ID : ∀ r:ℝ, 0<r → (r/2)^(-θ)*h=r^(-θ) := by
    intro r rp
    rw [show r/2=r*(1/2) by ring,Real.mul_rpow rp.le (by norm_num),Real.rpow_neg (by norm_num : 0≤(1/2:ℝ))]
    change r^(-θ)*h⁻¹*h=r^(-θ)
    field_simp
  -- If the first term is retained, we have a geometric residual credit.
  have strong : ∀ n x, 0<x → Y<x →
      ((ladder n x).map (fun r => if Y<r then r^(-θ) else 0)).sum ≤
        (Y^(-θ)-h*x^(-θ))/(1-h) := by
    intro m; induction m with
    | zero =>
      intro t tp yt
      have a := Real.rpow_le_rpow_of_nonpos YP yt.le (show -θ≤0 by linarith)
      have hmul := mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg tp.le (-θ))
      change 0 ≤ _
      exact div_nonneg (by linarith) (by linarith)
    | succ m ih =>
      intro t tp yt
      simp only [ladder,List.map_cons,List.sum_cons,if_pos yt]
      by_cases yt2 : Y<t/2
      · have q := ih (t/2) (by positivity) yt2
        apply (add_le_add_left q _).trans
        apply le_of_eq
        have id := ID t tp
        field_simp [show 1-h≠0 by linarith] <;> nlinarith only [id]
      · have skip : ((ladder m (t/2)).map (fun r => if Y<r then r^(-θ) else 0)).sum=0 := by
          have upper (j : ℕ) (z : ℝ) (zp : 0<z) : ∀ r∈ladder j z,r≤z := by
            induction j generalizing z with
            | zero => simp [ladder]
            | succ j hj =>
              intro r hr
              rcases List.mem_cons.mp hr with rfl|hr
              · exact le_rfl
              · exact (hj _ (by positivity) _ hr).trans (by linarith)
          apply List.sum_eq_zero
          intro a ha; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
          exact if_neg (not_lt.mpr ((upper _ _ (by positivity) _ hr).trans (not_lt.mp yt2)))
        rw [skip,add_zero,le_div_iff₀ (sub_pos.mpr h1)]
        have val := Real.rpow_le_rpow_of_nonpos YP yt.le (show -θ≤0 by linarith)
        linarith
  by_cases yx : Y<x
  · apply (strong n x xp yx).trans
    exact div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg hp.le (Real.rpow_nonneg xp.le _))) (sub_nonneg.mpr h1.le)
  · have skip : ((ladder n x).map (fun r => if Y<r then r^(-θ) else 0)).sum=0 := by
      induction n generalizing x with
      | zero => rfl
      | succ n hn =>
        simp only [ladder,List.map_cons,List.sum_cons,if_neg yx,zero_add]
        exact hn _ (by positivity) (by linarith)
    rw [skip]; exact div_nonneg (Real.rpow_nonneg YP.le _) (sub_nonneg.mpr h1.le)
end GS.Levels
