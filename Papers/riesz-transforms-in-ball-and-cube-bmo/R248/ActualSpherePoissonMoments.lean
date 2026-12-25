import R248.ActualSphereHarmonicEnergy
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma spherePoisson_mass {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=1 := by
  simpa using (spherePoisson_reproduces_pos hd hρ hρ1 v
    (H:=fun _=>1) contDiff_const (sphereLaplacian_const 1))

lemma sphereHom_inner {d:ℕ} (v:Space d):SphereHom 1 (fun x=>⟪x,v⟫_ℝ) := by
  refine ⟨?_,?_⟩
  · have he: (fun x:Space d=>⟪x,v⟫_ℝ)=(fun x=>⟪v,x⟫_ℝ):=funext (fun x=>real_inner_comm v x)
    rw [he]
    exact (innerSL ℝ v).contDiff
  · intro r hr x
    rw [real_inner_smul_left,pow_one]

lemma spherePoisson_first_moment {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,⟪u.1,v.1⟫_ℝ *spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=ρ := by
  have hH:=sphereHom_degree_one_harmonic (sphereHom_inner v.1)
  have h:=spherePoisson_reproduces_pos hd hρ hρ1 v (hH.1.smooth.of_le (by simp)) hH.2
  change (∫ u:UnitSphere d,⟪u.1,v.1⟫_ℝ * spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
    ⟪spherePole ρ v,v.1⟫_ℝ at h
  rw [spherePole,real_inner_smul_left,real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow,mul_one] at h
  exact h

lemma sphereInner_partial {d:ℕ} (v x:Space d) (i:Fin d):
    spherePartial (fun y=>⟪y,v⟫_ℝ) i x=v i := by
  have he:(fun x:Space d=>⟪x,v⟫_ℝ)=(innerSL ℝ v:Space d→ℝ):=by
    funext x
    exact real_inner_comm v x
  unfold spherePartial
  rw [he,ContinuousLinearMap.fderiv,innerSL_apply,sphereAxis_inner]
lemma sphereInner_gradient {d:ℕ} (v x:Space d):sphereGradient (fun y=>⟪y,v⟫_ℝ) x=v := by
  apply PiLp.ext
  intro i
  exact sphereInner_partial v x i

lemma sphereZonalQuadratic_harmonic {d:ℕ} (hd:0<d) (v:UnitSphere d):
    SphereHarmonic 2 (fun x=>⟪x,v.1⟫_ℝ^2-‖x‖^2/(d:ℝ)) := by
  have hL:=sphereHom_inner v.1
  have hLh:=sphereHom_degree_one_harmonic hL
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hD: (fun x:Space d=>⟪x,v.1⟫_ℝ^2-‖x‖^2/(d:ℝ)) =
      (fun x=>⟪x,v.1⟫_ℝ * ⟪x,v.1⟫_ℝ-(d:ℝ)⁻¹*‖x‖^2) :=by funext x;ring
  rw [hD]
  refine ⟨sphereHom_sub (sphereHom_mul hL hL) (sphereHom_const_mul sphereNormSq_hom _),?_⟩
  intro x
  rw [sphereLaplacian_sub ((hL.smooth.mul hL.smooth).of_le (by simp))
    ((contDiff_const.mul sphereNormSq_smooth).of_le (by simp)),
    sphereLaplacian_product (hL.smooth.of_le (by simp)) (hL.smooth.of_le (by simp)),
    sphereLaplacian_const_mul (sphereNormSq_smooth.of_le (by simp)),
    hLh.2 x,sphereInner_gradient,sphereNormSq_laplacian,
    real_inner_self_eq_norm_sq,sphere_unit_norm]
  field_simp [hdR.ne']

lemma spherePoissonKernel_cont {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (v:UnitSphere d):
    Continuous (fun u:UnitSphere d=>spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ) := by
  unfold spherePoissonScalar R248.SphereBetaAlgebra.D_rho
  let f:UnitSphere d→ℝ:=fun u=>1-2*ρ*⟪u.1,v.1⟫_ℝ+ρ^2
  have hF:Continuous f:=by unfold f;fun_prop
  have h0:∀ u,0<f u:=by
    intro u
    exact R248.SphereBetaAlgebra.D_rho_pos hρ hρ1 (sphereInner_abs_le u v)
  exact continuous_const.div (hF.rpow_const (fun u=>Or.inl (h0 u).ne')) (fun u=>(Real.rpow_pos_of_pos (h0 u) _).ne')

lemma sphereProb_integrable_cont {d:ℕ} (hd:0<d) {f:UnitSphere d→ℝ} (hf:Continuous f):
    Integrable f (sphereProb d) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI:=sphereProb_probability hd
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma spherePoisson_second_moment {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,⟪u.1,v.1⟫_ℝ^2*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d) =
      ρ^2+(1-ρ^2)/(d:ℝ) := by
  have hH:=sphereZonalQuadratic_harmonic (by omega) v
  have h:=spherePoisson_reproduces_pos hd hρ hρ1 v (hH.1.smooth.of_le (by simp)) hH.2
  have hC:=spherePoissonKernel_cont hρ.le hρ1 v
  have ht:Continuous (fun u:UnitSphere d=>⟪u.1,v.1⟫_ℝ):=continuous_subtype_val.inner continuous_const
  have hi:=sphereProb_integrable_cont (by omega) ((ht.pow 2).mul hC)
  have hP:=sphereProb_integrable_cont (by omega) hC
  simp only [sphere_unit_norm,one_pow,one_div,sub_mul] at h
  rw [integral_sub hi (hP.const_mul _),integral_const_mul,spherePoisson_mass hd hρ hρ1 v,mul_one] at h
  rw [spherePole,real_inner_smul_left,real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow,mul_one,
    norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm,mul_one] at h
  ring_nf at h ⊢
  linarith

lemma spherePoisson_variance {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,(⟪u.1,v.1⟫_ℝ-ρ)^2*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
      (1-ρ^2)/(d:ℝ) := by
  let P (u:UnitSphere d):=spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ
  let t (u:UnitSphere d):=⟪u.1,v.1⟫_ℝ
  have hc:Continuous P:=spherePoissonKernel_cont hρ.le hρ1 v
  have ht:Continuous t:=continuous_subtype_val.inner continuous_const
  have h1:=sphereProb_integrable_cont (by omega) ((ht.pow 2).mul hc)
  have h2:Integrable (fun u=>2*ρ*t u*P u) (sphereProb d):=sphereProb_integrable_cont (by omega) ((continuous_const.mul ht).mul hc)
  have h3:Integrable (fun u=>ρ^2*P u) (sphereProb d):=sphereProb_integrable_cont (by omega) (continuous_const.mul hc)
  change (∫ u:UnitSphere d,(t u-ρ)^2*P u ∂sphereProb d)=_
  calc
    _=∫ u:UnitSphere d,t u^2*P u-2*ρ*t u*P u+ρ^2*P u ∂sphereProb d:=by
      apply integral_congr_ae
      exact Eventually.of_forall (fun _=>by ring)
    _=_:=by
      have ha:=integral_add (h1.sub h2) h3
      have hb:=integral_sub h1 h2
      change (∫ u:UnitSphere d,t u^2*P u-2*ρ*t u*P u+ρ^2*P u ∂sphereProb d)=_ 
      rw [show (∫ u:UnitSphere d,t u^2*P u-2*ρ*t u*P u+ρ^2*P u ∂sphereProb d) = 
        (∫ u:UnitSphere d,t u^2*P u-2*ρ*t u*P u ∂sphereProb d)+
        (∫ u:UnitSphere d,ρ^2*P u ∂sphereProb d) from ha,
        show (∫ u:UnitSphere d,t u^2*P u-2*ρ*t u*P u ∂sphereProb d)=
        (∫ u:UnitSphere d,t u^2*P u ∂sphereProb d)-(∫ u:UnitSphere d,2*ρ*t u*P u ∂sphereProb d) from hb]
      simp_rw [mul_assoc (2*ρ),integral_const_mul]
      unfold t P
      rw [spherePoisson_first_moment hd hρ hρ1,spherePoisson_second_moment hd hρ hρ1,spherePoisson_mass hd hρ hρ1]
      ring

#print axioms spherePoisson_variance
end
end R248.Actual
