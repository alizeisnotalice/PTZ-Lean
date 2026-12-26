import R248.ActualSphereRadialPower
namespace R248.Actual
open Finset Filter Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereGreenField {d:ℕ} (h g:Space d→ℝ) (x:Space d):Space d :=
  h x • sphereGradient g x-g x • sphereGradient h x

lemma spherePartial_contDiffAt {d:ℕ} {f:Space d→ℝ} {x:Space d} {n m:WithTop ℕ∞}
    (hf:ContDiffAt ℝ n f x) (hm:m+1≤n) (i:Fin d):ContDiffAt ℝ m (spherePartial f i) x := by
  unfold spherePartial
  exact (hf.fderiv_right hm).clm_apply contDiffAt_const

lemma sphereGradient_contDiffAt {d:ℕ} {f:Space d→ℝ} {x:Space d} {n m:WithTop ℕ∞}
    (hf:ContDiffAt ℝ n f x) (hm:m+1≤n):
    ContDiffAt ℝ m (sphereGradient f) x := by
  unfold sphereGradient
  have hcoords : ContDiffAt ℝ m (fun y:Space d=>fun i:Fin d=>spherePartial f i y) x :=
    contDiffAt_pi.mpr (fun i=>spherePartial_contDiffAt hf hm i)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin d=>ℝ)).symm.contDiff.contDiffAt.comp x hcoords

lemma sphereGreenField_contDiffAt {d:ℕ} {h g:Space d→ℝ} {x:Space d}
    (hh:ContDiffAt ℝ 2 h x) (hg:ContDiffAt ℝ 2 g x):
    ContDiffAt ℝ 1 (sphereGreenField h g) x := by
  unfold sphereGreenField
  exact ((hh.of_le (by norm_num:(1:WithTop ℕ∞)≤2)).smul (sphereGradient_contDiffAt hg (by norm_num))).sub
    ((hg.of_le (by norm_num:(1:WithTop ℕ∞)≤2)).smul (sphereGradient_contDiffAt hh (by norm_num)))

theorem sphereGreenField_divergence {d:ℕ} {h g:Space d→ℝ} {x:Space d}
    (hh:ContDiffAt ℝ 2 h x) (hg:ContDiffAt ℝ 2 g x):
    sphereDivergence (sphereGreenField h g) x =
      h x*sphereLaplacian g x-g x*sphereLaplacian h x := by
  unfold sphereDivergence sphereLaplacian
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hh0:=hh.differentiableAt (by norm_num)
  have hg0:=hg.differentiableAt (by norm_num)
  have hhp: DifferentiableAt ℝ (spherePartial h i) x :=
    (spherePartial_contDiffAt hh (show 1+1≤(2:WithTop ℕ∞) by norm_num) i).differentiableAt le_rfl
  have hgp: DifferentiableAt ℝ (spherePartial g i) x :=
    (spherePartial_contDiffAt hg (show 1+1≤(2:WithTop ℕ∞) by norm_num) i).differentiableAt le_rfl
  have he:(fun y=>sphereGreenField h g y i)=fun y=>h y*spherePartial g i y-g y*spherePartial h i y := by
    funext y
    rfl
  rw [he,spherePartial_sub (hh0.mul hgp) (hg0.mul hhp),
    spherePartial_mul hh0 hgp,spherePartial_mul hg0 hhp]
  ring

lemma sphereGreenField_flux {d:ℕ} (h g:Space d→ℝ) (x v:Space d):
    ⟪v,sphereGreenField h g x⟫_ℝ=
      h x*fderiv ℝ g x v-g x*fderiv ℝ h x v := by
  unfold sphereGreenField
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    sphere_fderiv_inner,sphere_fderiv_inner]
  rw [real_inner_comm (sphereGradient g x) v,real_inner_comm (sphereGradient h x) v]

#print axioms sphereGreenField_divergence
end
end R248.Actual
