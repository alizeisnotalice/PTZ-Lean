import R248.ActualSphereHomogeneous
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereNormSq_smooth {d:ℕ}:ContDiff ℝ ⊤ (fun x:Space d=>‖x‖^2):=
  contDiff_norm_sq ℝ
lemma sphereNormSq_hom {d:ℕ}:SphereHom 2 (fun x:Space d=>‖x‖^2) := by
  refine ⟨sphereNormSq_smooth,?_⟩
  intro r hr x
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow]
lemma sphereNormSq_partial {d:ℕ} (i:Fin d) (x:Space d):
    spherePartial (fun x:Space d=>‖x‖^2) i x=2*x i := by
  simpa using spherePartial_normSq_shift (0:Space d) x i
lemma sphereNormSq_laplacian {d:ℕ} (x:Space d):
    sphereLaplacian (fun x:Space d=>‖x‖^2) x=2*(d:ℝ) := by
  unfold sphereLaplacian
  have he:(∀ i:Fin d,spherePartial (fun x:Space d=>‖x‖^2) i=(fun x:Space d=>2*x i)):=by
    intro i;funext x;exact sphereNormSq_partial i x
  have he2 (i:Fin d):spherePartial (fun y:Space d=>2*y i) i x=2:=by
    rw [spherePartial_const_mul (sphere_coord_proj_differentiable i x),spherePartial_coord,if_pos rfl,mul_one]
  simp_rw [he,he2]
  simp [mul_comm]

lemma sphereRadialNat_smooth {d:ℕ} (k:ℕ):ContDiff ℝ ⊤ (fun x:Space d=>(‖x‖^2)^k):=
  sphereNormSq_smooth.pow k
lemma sphereRadialNat_hom {d:ℕ} (k:ℕ):SphereHom (2*k) (fun x:Space d=>(‖x‖^2)^k) := by
  refine ⟨sphereRadialNat_smooth k,?_⟩
  intro r hr x
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,mul_pow,pow_mul]

lemma sphereRadialNat_partial_succ {d:ℕ} (k:ℕ) (i:Fin d) (x:Space d):
    spherePartial (fun x:Space d=>(‖x‖^2)^(k+1)) i x =
      2*((k+1:ℕ):ℝ)*(‖x‖^2)^k*x i := by
  unfold spherePartial
  have H:=((hasDerivAt_pow (k+1) (‖x‖^2)).hasFDerivAt.comp x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt)
  change HasFDerivAt (fun y:Space d=>(‖y‖^2)^(k+1)) _ x at H
  rw [H.fderiv]
  simp only [Nat.add_sub_cancel,ContinuousLinearMap.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,innerSL_apply,ContinuousLinearMap.one_apply]
  rw [sphereAxis_inner]
  ring

lemma sphereLaplacian_product {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
    (x:Space d):sphereLaplacian (fun y=>f y*g y) x =
    sphereLaplacian f x*g x + 2*⟪sphereGradient f x,sphereGradient g x⟫_ℝ +
      f x*sphereLaplacian g x := by
  unfold sphereLaplacian
  rw [Finset.sum_mul,PiLp.inner_apply,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he:spherePartial (fun y=>f y*g y) i=(fun y=>spherePartial f i y*g y+f y*spherePartial g i y) :=
    funext (fun y=>spherePartial_mul (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) i)
  have hfp:= (spherePartial_contDiff_of_two hf i).differentiable le_rfl x
  have hgp:= (spherePartial_contDiff_of_two hg i).differentiable le_rfl x
  have hfd:=hf.differentiable (by norm_num) x
  have hgd:=hg.differentiable (by norm_num) x
  rw [he,spherePartial_add (hfp.mul hgd) (hfd.mul hgp),spherePartial_mul hfp hgd,spherePartial_mul hfd hgp]
  rw [sphereGradient_apply,sphereGradient_apply,RCLike.inner_apply]
  simp only [RCLike.conj_to_real,mul_comm]
  ring

lemma sphereRadialNat_laplacian_succ {d:ℕ} (k:ℕ) (x:Space d):
    sphereLaplacian (fun x:Space d=>(‖x‖^2)^(k+1)) x =
      2*((k+1:ℕ):ℝ)*(2*(k:ℝ)+(d:ℝ))*(‖x‖^2)^k := by
  induction k with
  | zero=>simpa using sphereNormSq_laplacian x
  | succ k ih=>
    have he:(fun x:Space d=>(‖x‖^2)^(k+1+1))=(fun x:Space d=>(‖x‖^2)^(k+1)*‖x‖^2):=by funext x;rw [pow_succ]
    rw [he,sphereLaplacian_product (sphereRadialNat_smooth (k+1) |>.of_le (by simp))
      (sphereNormSq_smooth.of_le (by simp)),ih,sphereNormSq_laplacian]
    have hgrad: sphereGradient (fun x:Space d=>(‖x‖^2)^(k+1)) x =
        (2*((k+1:ℕ):ℝ)*(‖x‖^2)^k) • x := by
      apply PiLp.ext
      intro i
      rw [sphereGradient_apply,sphereRadialNat_partial_succ]
      rfl
    have hgrad2: sphereGradient (fun x:Space d=>‖x‖^2) x=(2:ℝ) • x := by
      apply PiLp.ext
      intro i
      rw [sphereGradient_apply,sphereNormSq_partial]
      rfl
    rw [hgrad,hgrad2,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    simp only [Nat.cast_succ,pow_succ (‖x‖^2) k]
    ring

lemma sphereHarmonic_radial_laplacian {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f)
    (k:ℕ) (x:Space d):
    sphereLaplacian (fun y=>(‖y‖^2)^(k+1)*f y) x=
      (2*((k+1:ℕ):ℝ)*(2*(k:ℝ)+2*(l:ℝ)+(d:ℝ)))*((‖x‖^2)^k*f x) := by
  rw [sphereLaplacian_product (sphereRadialNat_smooth (k+1) |>.of_le (by simp))
    (hf.1.smooth.of_le (by simp)),hf.2 x,sphereRadialNat_laplacian_succ]
  have hgrad: sphereGradient (fun x:Space d=>(‖x‖^2)^(k+1)) x =
      (2*((k+1:ℕ):ℝ)*(‖x‖^2)^k) • x := by
    apply PiLp.ext
    intro i
    rw [sphereGradient_apply,sphereRadialNat_partial_succ]
    rfl
  rw [hgrad,real_inner_smul_left,real_inner_comm (sphereGradient f x) x,sphereHom_Euler hf.1]
  ring

#print axioms sphereHarmonic_radial_laplacian
end
end R248.Actual
