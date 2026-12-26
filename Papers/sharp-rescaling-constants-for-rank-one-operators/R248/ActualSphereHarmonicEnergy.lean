import R248.ActualSphereHarmonicDecomp
import Mathlib.Analysis.SpecialFunctions.Integrals
namespace R248.Actual
open Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereHom_ball_polar {d n:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom n f):
    (∫ x in ball (0:Space d) 1,f x)=
      (∫ u:UnitSphere d,f u.1 ∂sphereSurface d)/((d:ℝ)+n) := by
  have hi:IntegrableOn f (ball (0:Space d) 1) :=
    (hf.smooth.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space d) 1)).mono_set ball_subset_closedBall
  rw [←integral_indicator measurableSet_ball,
    sphere_polar_integral_radial_first hd ((integrable_indicator_iff measurableSet_ball).mpr hi)]
  let A:=∫ u:UnitSphere d,f u.1 ∂sphereSurface d
  have he:∀ r∈Ioi (0:ℝ),r^(d-1)*(∫ u:UnitSphere d,(ball (0:Space d) 1).indicator f (r • u.1) ∂sphereSurface d)=
      (Ioo (0:ℝ) 1).indicator (fun r=>r^(d-1+n)*A) r := by
    intro r hr
    have hr0:0<r:=hr
    have hu:∀ u:UnitSphere d, r • u.1 ∈ ball (0:Space d) 1 ↔ r<1:=by
      intro u
      simp [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,sphere_unit_norm]
    by_cases hr1:r<1
    · simp_rw [indicator_of_mem ((hu _).mpr hr1),hf.scale r hr0,integral_const_mul]
      rw [indicator_of_mem (show r∈Set.Ioo (0:ℝ) 1 from ⟨hr0,hr1⟩),pow_add]
      unfold A
      ring
    · have hg:(fun u:UnitSphere d=>(ball (0:Space d) 1).indicator f (r • u.1))=0:=by
        funext u
        exact indicator_of_notMem (fun h=>hr1 ((hu u).mp h)) _
      rw [hg]
      simp [show r∉Set.Ioo (0:ℝ) 1 from fun h=>hr1 h.2]
  rw [setIntegral_congr_fun measurableSet_Ioi he]
  rw [setIntegral_indicator measurableSet_Ioo,show Ioi (0:ℝ) ∩ Ioo 0 1 = Ioo 0 1 from
    inter_eq_right.mpr (fun x hx=>hx.1)]
  rw [integral_mul_const]
  have hI : (∫ r in Ioo (0:ℝ) 1,r^(d-1+n))=1/((d:ℝ)+n) := by
    rw [←MeasureTheory.integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    -- Ioo and Ioc differ by the single endpoint.
    rw [integral_pow]
    have hcast:((d-1+n:ℕ):ℝ)+1=(d:ℝ)+n:=by rw [Nat.cast_add,Nat.cast_sub (by omega)];push_cast;ring
    rw [hcast]
    simp
  rw [hI]
  unfold A
  ring

lemma sphereHarmonic_gradient_cont {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f):
    Continuous (sphereGradient f) :=
  continuous_iff_continuousAt.mpr (fun _=>(sphereGradient_contDiffAt hf.1.smooth.contDiffAt
    (show 1+1≤(⊤:WithTop ℕ∞) by simp)).continuousAt)

lemma sphereHarmonic_gradient_scale {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic (l+1) f)
    {r:ℝ} (hr:0<r) (x:Space d):
    sphereGradient f (r • x)=r^l • sphereGradient f x := by
  apply PiLp.ext
  intro i
  exact (sphereHom_partial hf.1 i).scale r hr x

lemma sphereHarmonic_gradient_zero {d:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic 0 f) (x:Space d):
    sphereGradient f x=0 := by
  have he:f=(fun _=>f 0):=funext (sphereHom_degree_zero_const hf.1)
  rw [he]
  apply PiLp.ext
  intro i
  simp [sphereGradient_apply,spherePartial]

lemma sphereGradient_product_field_div {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
    (x:Space d):
    sphereDivergence (fun y=>f y • sphereGradient g y) x =
      ⟪sphereGradient f x,sphereGradient g x⟫_ℝ+f x*sphereLaplacian g x := by
  unfold sphereDivergence sphereLaplacian
  rw [Finset.mul_sum,PiLp.inner_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change spherePartial (fun y=>f y*spherePartial g i y) i x = _
  rw [spherePartial_mul (hf.differentiable (by norm_num) x)
    ((spherePartial_contDiff_of_two hg i).differentiable le_rfl x),
    sphereGradient_apply,sphereGradient_apply,RCLike.inner_apply]
  simp [mul_comm]

lemma sphereHarmonic_gradient_contDiff {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f):
    ContDiff ℝ 1 (sphereGradient f) :=
  contDiff_iff_contDiffAt.mpr (fun _=>sphereGradient_contDiffAt hf.1.smooth.contDiffAt (by simp))

/-- Actual Green identity on the genuine unit ball for two harmonic functions. -/
lemma sphereHarmonic_ball_energy {d l m:ℕ} (hd:0<d) {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g):
    (∫ x in ball (0:Space d) 1,⟪sphereGradient f x,sphereGradient g x⟫_ℝ)=
      (m:ℝ)*(∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d) := by
  have hF:ContDiff ℝ 1 (fun y=>f y • sphereGradient g y):=
    (hf.1.smooth.of_le (by simp)).smul (sphereHarmonic_gradient_contDiff hg)
  have h:=sphere_ball_flux hd (R:=1) zero_lt_one hF
  have hdiv:∀ x,sphereDivergence (fun y=>f y • sphereGradient g y) x =
      ⟪sphereGradient f x,sphereGradient g x⟫_ℝ := by
    intro x
    rw [sphereGradient_product_field_div (hf.1.smooth.of_le (by simp))
      (hg.1.smooth.of_le (by simp)),hg.2 x,mul_zero,add_zero]
  simp_rw [hdiv,one_pow,one_mul,sphereFluxAngular,one_smul] at h
  rw [h,←integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [real_inner_smul_right,real_inner_comm (sphereGradient g u.1) u.1,sphereHom_Euler hg.1]
  ring

lemma sphereHarmonic_orthogonal {d l m:ℕ} (hd:0<d) (hlm:l≠m) {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g):
    (∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d)=0 := by
  have h1:=sphereHarmonic_ball_energy hd hf hg
  have h2:=sphereHarmonic_ball_energy hd hg hf
  simp_rw [real_inner_comm (sphereGradient f _) (sphereGradient g _),mul_comm (g _) (f _)] at h2
  rw [h1] at h2
  have hne : (m:ℝ)-(l:ℝ)≠0:=by exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hlm)
  have H:( (m:ℝ)-(l:ℝ))*(∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d)=0 := by linarith
  exact (mul_eq_zero.mp H).resolve_left hne

def sphereTangentGradient {d:ℕ} (f:Space d→ℝ) (u:UnitSphere d):Space d :=
  sphereGradient f u.1-⟪sphereGradient f u.1,u.1⟫_ℝ • u.1

lemma sphereTangentGradient_pair {d l m:ℕ} {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g) (u:UnitSphere d):
    ⟪sphereTangentGradient f u,sphereTangentGradient g u⟫_ℝ =
      ⟪sphereGradient f u.1,sphereGradient g u.1⟫_ℝ-(l:ℝ)*m*(f u.1*g u.1) := by
  unfold sphereTangentGradient
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (sphereGradient g u.1) u.1,real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow]
  simp_rw [sphereHom_Euler hf.1,sphereHom_Euler hg.1]
  ring

lemma sphereHarmonic_gradient_product_hom {d l m:ℕ} {f g:Space d→ℝ}
    (hf:SphereHarmonic (l+1) f) (hg:SphereHarmonic (m+1) g):
    SphereHom (l+m) (fun x=>⟪sphereGradient f x,sphereGradient g x⟫_ℝ) := by
  refine ⟨?_,?_⟩
  · rw [show (fun x=>⟪sphereGradient f x,sphereGradient g x⟫_ℝ)=
      fun x=>∑ i:Fin d,spherePartial f i x*spherePartial g i x by
        funext x
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro i hi
        rw [sphereGradient_apply,sphereGradient_apply,RCLike.inner_apply]
        simp [mul_comm]]
    exact ContDiff.sum (fun i hi=>(spherePartial_contDiff hf.1.smooth i).mul (spherePartial_contDiff hg.1.smooth i))
  · intro r hr x
    rw [sphereHarmonic_gradient_scale hf hr,sphereHarmonic_gradient_scale hg hr,
      real_inner_smul_left,real_inner_smul_right,pow_add]
    ring

/-- The true tangent gradients are orthogonal in differing harmonic degrees;
the squared-energy eigenvalue is m(m+d−2). -/
theorem sphereHarmonic_tangent_energy {d l m:ℕ} (hd:2≤d) {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g):
    (∫ u:UnitSphere d,⟪sphereTangentGradient f u,sphereTangentGradient g u⟫_ℝ ∂sphereSurface d)=
      (m:ℝ)*((m:ℝ)+(d:ℝ)-2)*(∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d) := by
  by_cases hl:l=0
  · subst l
    have hgrad:=sphereHarmonic_gradient_zero hf
    simp_rw [sphereTangentGradient,hgrad,inner_zero_left,zero_smul,sub_zero,inner_zero_left,integral_zero]
    by_cases hm:m=0
    · simp [hm]
    · rw [sphereHarmonic_orthogonal (by omega) (Ne.symm hm) hf hg,mul_zero]
  by_cases hm:m=0
  · subst m
    have hgrad:=sphereHarmonic_gradient_zero hg
    simp_rw [sphereTangentGradient,hgrad,inner_zero_left,zero_smul,sub_zero,inner_zero_right,integral_zero,Nat.cast_zero,zero_mul]
  obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hl
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm
  have h1:=sphereHarmonic_ball_energy (by omega) hf hg
  rw [sphereHom_ball_polar (by omega) (sphereHarmonic_gradient_product_hom hf hg)] at h1
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hpos:0<(d:ℝ)+(l+m:ℕ):=by positivity
  have hh:= (div_eq_iff hpos.ne').mp h1
  simp_rw [sphereTangentGradient_pair hf hg]
  have hA:Integrable (fun u:UnitSphere d=>⟪sphereGradient f u.1,sphereGradient g u.1⟫_ℝ) (sphereSurface d):=
    sphere_integrable_cont ((sphereHarmonic_gradient_cont hf).comp continuous_subtype_val |>.inner
      ((sphereHarmonic_gradient_cont hg).comp continuous_subtype_val))
  have hB:Integrable (fun u:UnitSphere d=>f u.1*g u.1) (sphereSurface d):=
    sphere_integrable_cont ((hf.1.smooth.continuous.comp continuous_subtype_val).mul
      (hg.1.smooth.continuous.comp continuous_subtype_val))
  rw [integral_sub hA (hB.const_mul _),integral_const_mul,hh]
  push_cast
  ring

#print axioms sphereHarmonic_orthogonal
#print axioms sphereHarmonic_tangent_energy
end
end R248.Actual
