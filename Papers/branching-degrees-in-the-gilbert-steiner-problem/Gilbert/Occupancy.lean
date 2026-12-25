import Gilbert.WeightedSubset
noncomputable section
namespace GS.Levels
theorem axial_scal (c p:ℝ) (φ:ℝ→ℝ) (xs:List ℝ) :
    axial p (fun x=>c*φ x) xs=c*axial p φ xs := by
  induction xs with
  | nil => simp [axial]
  | cons x xs ih => simp only [axial,ih]; ring

theorem selected_scal (c:ℝ) (φ:ℝ→ℝ) (xs:List ℝ) :
    selected (fun x=>c*φ x) xs=c*selected φ xs := by
  dsimp only [selected]
  convert sum_scal c xs (fun x=>x*φ x) using 3
  funext x;ring

theorem axial_le_selected {p:ℝ} (pp:0<p) (p1:p<1) (xs:List ℝ) (a:Admissible xs)
    (φ:ℝ→ℝ) (fr:∀ x∈xs,φ x∈Set.Icc (0:ℝ) 1) :
    axial p φ xs ≤ (selected φ xs)^p := by
  have D : 0≤defect p φ xs := List.sum_nonneg (fun y hy=>by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (Real.rpow_nonneg (positive_levels _ a _ hr).le p)
      (le_min (fr _ hr).1 (sub_nonneg.mpr (fr _ hr).2)))
  have G := first_gap p pp p1 φ xs a fr
  linarith only [G,mul_nonneg (by have := sub_pos.mpr p1;positivity : 0≤p*(1-p)*(2:ℝ)^(p-2)/4) D]

/-- Strict axial factor on light levels, including zeroed-out heavy levels. -/
theorem light_axial {p:ℝ} (pp:0<p) (p1:p<1) (xs:List ℝ) (a:Admissible xs)
    (φ:ℝ→ℝ) (fr:∀ r∈xs,φ r∈Set.Icc (0:ℝ) (1/2)) :
    axial p φ xs ≤ (2:ℝ)^(p-1)*(selected φ xs)^p := by
  have F0:0≤selected φ xs := (selected_bounds φ xs a (fun r hr=>⟨(fr _ hr).1,by linarith [(fr _ hr).2]⟩)).1
  have G := axial_le_selected pp p1 xs a (fun x=>2*φ x) (fun r hr => ⟨by dsimp only;linarith [(fr _ hr).1],by dsimp only;linarith [(fr _ hr).2]⟩)
  rw [axial_scal,selected_scal,Real.mul_rpow (by norm_num : 0≤(2:ℝ)) F0] at G
  rw [Real.rpow_sub_one (by norm_num : (2:ℝ)≠0)];linarith

/-- The small signed populations in the majority-level branch. Both L¹ bounds
are used multiplicatively; no independence or Cauchy heuristic is assumed. -/
theorem small_populations {p x K s₀:ℝ} (pp:0<p) (xp:0<x) (K0:0≤K) (sp:0≤s₀)
    (n:ℕ) (φ s:ℝ→ℝ) (h0:∀ r∈ladder n x,0≤s r)
    (hK:∀ r∈ladder n x,s r≤K*min (φ r) (1-φ r)) :
    let xs := ladder n x
    let small := (xs.map (fun r => r^p * (if s r<s₀ then s r else 0))).sum
    small^2 ≤ (s₀*x^p/(1-(1/2:ℝ)^p))*(K*defect p φ xs) := by
  let xs:=ladder n x
  let f:=fun r:ℝ => if s r<s₀ then s r else 0
  let W := (xs.map (fun r=>r^p*f r)).sum
  have r0 r (hr:r∈xs) := (positive_levels _ (ladder_admissible _ _ xp).1 r hr).le
  have f0 r (hr:r∈xs) : 0≤f r := by dsimp only [f]; split_ifs <;> first | exact h0 _ hr | rfl
  have fs r (hr:r∈xs) : f r≤s₀ := by dsimp only [f]; split_ifs with h;exact h.le;exact sp
  have fK r (hr:r∈xs) : f r≤K*min (φ r) (1-φ r) := by
    dsimp only [f];split_ifs;exact hK _ hr;exact (h0 _ hr).trans (hK _ hr)
  have W0:0≤W := List.sum_nonneg fun y hy => by
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hy
    exact mul_nonneg (Real.rpow_nonneg (r0 r hr) _) (f0 r hr)
  have ma:=sum_cmp xs (fun r=>r^p*f r) (fun r=>s₀*r^p) (fun r hr=>by
    dsimp only; rw [mul_comm s₀]; exact mul_le_mul_of_nonneg_left (fs r hr) (Real.rpow_nonneg (r0 r hr) _))
  rw [sum_scal] at ma
  have mb:=sum_cmp xs (fun r=>r^p*f r) (fun r=>K*(r^p*min (φ r) (1-φ r))) (fun r hr=>by
    dsimp only; rw [mul_left_comm K];exact mul_le_mul_of_nonneg_left (fK _ hr) (Real.rpow_nonneg (r0 r hr) _))
  rw [sum_scal] at mb
  have mA: W≤s₀*x^p/(1-(1/2:ℝ)^p) := (ma.trans (mul_le_mul_of_nonneg_left (dyadic_sum_power pp n x xp) sp)).trans_eq (by ring)
  change W^2 ≤ _
  rw [sq]; exact mul_le_mul mA mb W0 (W0.trans mA)
end GS.Levels
