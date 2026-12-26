import AcuteSets.LaplaceCap

noncomputable section
namespace AcuteSets
open Set MeasureTheory
attribute [local irreducible] Certificate.c Certificate.b Certificate.originalGrid Certificate.grid
set_option maxHeartbeats 500000

theorem cap_rational_minorant {f r : ℚ} (hf0 : 0≤f) (hf1 : f≤1) (hr : 0≤r) :
    ((1-(1+r)/Certificate.P r 22-(1-f)*r^2/2:ℚ):ℝ)≤∫ u in Ioo 0 (f:ℝ),laplaceQuantileSq u := by
  have hf0' : 0≤(f:ℝ) := by exact_mod_cast hf0
  have hf1' : (f:ℝ)≤1 := by exact_mod_cast hf1
  have hr' : 0≤(r:ℝ) := by exact_mod_cast hr
  have h1 := laplace_cap hf0' hf1' hr'
  have h2 := mul_le_mul_of_nonneg_left (Certificate.exp_negative_le_inv_P hr 22) (by linarith : 0≤1+(r:ℝ))
  push_cast
  rw [div_eq_mul_inv]
  linarith

/-- A fold over an arbitrary finite rational list preserves the real
upper bound. No evaluation of the 81-element computed grid is assumed. -/
theorem grid_fold_le (f : ℚ) (xs : List (ℚ×ℚ)) (m : ℚ) (C : ℝ)
    (hm : (m:ℝ)≤C) (hxs : ∀ p∈xs,((p.1-(1-f)*p.2:ℚ):ℝ)≤C) :
    ((xs.foldl (fun m (x,y)=>max m (x-(1-f)*y)) m:ℚ):ℝ)≤C := by
  induction xs generalizing m with
  | nil => exact hm
  | cons p ps ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [Rat.cast_max]
      exact max_le hm (hxs p (List.mem_cons_self))
    · exact fun q hq=>hxs q (List.mem_cons_of_mem _ hq)

theorem grid_c_le_C2 {f : ℚ} (hf0 : 0≤f) (hf1 : f≤1) :
    (Certificate.c f:ℝ)≤∫ u in Ioo 0 (f:ℝ),laplaceQuantileSq u := by
  rw [Certificate.c_exact]
  apply grid_fold_le
  · simp only [Rat.cast_zero]
    exact integral_nonneg (fun u=>by unfold laplaceQuantileSq;positivity)
  · intro p hp
    unfold Certificate.originalGrid at hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hr : 0≤(i:ℚ)/10 := by positivity
    have he : ((1-(1+(i:ℚ)/10)/Certificate.P ((i:ℚ)/10) 22-(1-f)*((i:ℚ)/10)^2/2):ℚ)=1-(1+(i:ℚ)/10)/Certificate.P ((i:ℚ)/10) 22-(1-f)*(((i:ℚ)/10)*((i:ℚ)/10)/2) := by ring
    have h := cap_rational_minorant hf0 hf1 hr
    rw [he] at h
    exact h

theorem rational_beta_nonneg (f : ℚ) : 0≤Certificate.b f := by
  unfold Certificate.b
  positivity

theorem rational_beta_le_aperture {f : ℚ} (hf0 : 0≤f) (hf1 : f≤1) :
    (Certificate.b f:ℝ)≤apertureBeta f := by
  let z := betaZ (f:ℝ)
  let v := max 0 (4*(Certificate.c f:ℝ)-(f:ℝ))/(2403/100)
  have hv : 0≤v := by unfold v;positivity
  have hv' : v≤betaV (f:ℝ) := by
    unfold v betaV L2
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [max_comm 0]
    exact max_le_max_right _ (by linarith [grid_c_le_C2 hf0 hf1])
  have hsq := pow_le_pow_left₀ hv hv' 2
  have hL : ((Certificate.L f:ℚ):ℝ)=L1 f := by
    unfold Certificate.L L1
    simp only [Rat.cast_max]
    push_cast
    norm_num
  have he : ((Certificate.b f:ℚ):ℝ)=max (2*z/(4+z)) (v/2+3*v^2/8) := by
    unfold Certificate.b
    dsimp only
    simp only [Rat.cast_max]
    push_cast
    rw [hL]
    unfold z betaZ v Certificate.δ
    norm_num
    ring_nf
  rw [he]
  unfold apertureBeta
  apply max_le_max (le_refl _)
  nlinarith

end AcuteSets
