import Mathlib.Analysis.Calculus.MeanValue

/-! One-dimensional true first/second derivative Taylor receiver
on the literal unit segment, with explicit MVT and no expansion
premise. Draft. -/
noncomputable section
namespace Caloric.Actual
open Set Real

theorem actual_unit_second_order_remainder {f g q : ℝ→ℝ} {M : ℝ} (hM : 0≤M)
    (hf : ∀ u∈Icc (0:ℝ) 1,HasDerivAt f (g u) u)
    (hg : ∀ u∈Icc (0:ℝ) 1,HasDerivAt g (q u) u)
    (hq : ∀ u∈Icc (0:ℝ) 1,|q u|≤M) :
    |f 1-f 0-g 0|≤M := by
  let F (u : ℝ) := f u-g 0*u
  have hG : ∀ u∈Icc (0:ℝ) 1,‖g u-g 0‖≤M*u := by
    intro u hu
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (a:=0) (b:=1) (f:=g) (f':=q)
      (fun u hu=>(hg u hu).hasDerivWithinAt)
      (fun u hu=>by simpa [Real.norm_eq_abs] using hq u (Ico_subset_Icc_self hu)) u hu
    simpa using h
  have hF (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : HasDerivWithinAt F (g u-g 0) (Icc (0:ℝ) 1) u := by
    simpa [F,Pi.sub_def] using ((hf u hu).sub ((hasDerivAt_id u).const_mul (g 0))).hasDerivWithinAt (s:=Icc (0:ℝ) 1)
  have hb (u : ℝ) (hu : u∈Ico (0:ℝ) 1) : ‖g u-g 0‖≤M :=
    (hG u (Ico_subset_Icc_self hu)).trans (mul_le_of_le_one_right hM hu.2.le)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hF hb
  have he : F 1-F 0=f 1-f 0-g 0 := by unfold F;ring
  rw [he,Real.norm_eq_abs] at h
  exact h

/-- Exact first-difference receiver at the unit segment, including
arbitrary sign/speed for the parametrized variable. -/
theorem actual_unit_first_difference {f g : ℝ→ℝ} {M : ℝ}
    (hf : ∀ u∈Icc (0:ℝ) 1,HasDerivAt f (g u) u)
    (hg : ∀ u∈Icc (0:ℝ) 1,|g u|≤M) :
    |f 1-f 0|≤M := by
  simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun u hu=>(hf u hu).hasDerivWithinAt)
    (fun u hu=>by simpa [Real.norm_eq_abs] using hg u (Ico_subset_Icc_self hu))

end Caloric.Actual
