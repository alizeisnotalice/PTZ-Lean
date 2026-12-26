import R248.ActualSphereGreenField
namespace R248.Actual
open Finset
noncomputable section

lemma spherePartial_contDiff_of_two {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 2 f) (i:Fin d):
    ContDiff ℝ 1 (spherePartial f i) := by
  unfold spherePartial
  exact (hf.fderiv_right (by norm_num:1+1≤(2:WithTop ℕ∞))).clm_apply contDiff_const
lemma sphereLaplacian_sub {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g) (x:Space d):
    sphereLaplacian (fun y=>f y-g y) x=sphereLaplacian f x-sphereLaplacian g x := by
  unfold sphereLaplacian
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he : spherePartial (fun y=>f y-g y) i=fun y=>spherePartial f i y-spherePartial g i y :=
    funext (fun y=>spherePartial_sub (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) i)
  rw [he,spherePartial_sub ((spherePartial_contDiff_of_two hf i).differentiable le_rfl x)
    ((spherePartial_contDiff_of_two hg i).differentiable le_rfl x)]
lemma sphereLaplacian_add {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g) (x:Space d):
    sphereLaplacian (fun y=>f y+g y) x=sphereLaplacian f x+sphereLaplacian g x := by
  unfold sphereLaplacian
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he : spherePartial (fun y=>f y+g y) i=fun y=>spherePartial f i y+spherePartial g i y :=
    funext (fun y=>spherePartial_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) i)
  rw [he,spherePartial_add ((spherePartial_contDiff_of_two hf i).differentiable le_rfl x)
    ((spherePartial_contDiff_of_two hg i).differentiable le_rfl x)]
lemma sphereLaplacian_const_mul {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 2 f) (c:ℝ) (x:Space d):
    sphereLaplacian (fun y=>c*f y) x=c*sphereLaplacian f x := by
  unfold sphereLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : spherePartial (fun y=>c*f y) i=fun y=>c*spherePartial f i y :=
    funext (fun y=>spherePartial_const_mul (hf.differentiable (by norm_num) y) c i)
  rw [he,spherePartial_const_mul ((spherePartial_contDiff_of_two hf i).differentiable le_rfl x)]

end
end R248.Actual
