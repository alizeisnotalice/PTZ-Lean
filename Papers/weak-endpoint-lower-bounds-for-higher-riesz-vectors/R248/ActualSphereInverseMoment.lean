import R248.ActualSphereParamDeriv
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereInverseMass_integral {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,sphereInverseMass d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=(1-ρ^2)⁻¹ := by
  have h:=spherePoisson_mass hd hρ hρ1 v
  have hs:0<1-ρ^2:=by nlinarith
  unfold spherePoissonScalar at h
  simp_rw [div_eq_mul_inv,←Real.rpow_neg (D_rho_pos hρ.le hρ1 (sphereInner_abs_le _ _)).le] at h
  rw [integral_const_mul] at h
  unfold sphereInverseMass
  apply (mul_left_cancel₀ hs.ne')
  rw [mul_inv_cancel₀ hs.ne']
  exact h

lemma sphereInverseMass_integral_deriv {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,sphereInverseMassDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
      2*ρ/(1-ρ^2)^2 := by
  have hL:=sphereInverseMassIntegral_hasDeriv (by omega) hρ hρ1 v
  have he:(fun r=>∫ u:UnitSphere d,sphereInverseMass d r ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=ᶠ[𝓝 ρ]
      (fun r=>(1-r^2)⁻¹) :=by
    filter_upwards [Ioo_mem_nhds hρ hρ1] with r hr
    exact sphereInverseMass_integral hd hr.1 hr.2 v
  have hs:0<1-ρ^2:=by nlinarith
  have hR:HasDerivAt (fun r=>(1-r^2)⁻¹) (2*ρ/(1-ρ^2)^2) ρ := by
    convert ((hasDerivAt_const ρ (1:ℝ)).sub (hasDerivAt_pow 2 ρ)).inv hs.ne' using 1 <;>
      simp <;> ring
  exact hL.unique (hR.congr_of_eventuallyEq he)

def sphereInverseMoment (d:ℕ) (ρ t:ℝ):ℝ:=spherePoissonScalar d ρ t / D_rho ρ t

lemma sphereZonalPower_cont {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (p:ℝ) (v:UnitSphere d):
    Continuous (fun u:UnitSphere d=>(D_rho ρ ⟪u.1,v.1⟫_ℝ)^p) := by
  have hc:Continuous (fun u:UnitSphere d=>D_rho ρ ⟪u.1,v.1⟫_ℝ):=by unfold D_rho;fun_prop
  exact hc.rpow_const (fun u=>Or.inl (D_rho_pos hρ hρ1 (sphereInner_abs_le u v)).ne')

/-- Exact inverse-distance moment under the actual Poisson probability law,
derived by differentiating its true normalization identity. -/
theorem spherePoisson_inverse_moment {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,sphereInverseMoment d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d) =
      (1-ρ^2)⁻¹+4*ρ^2/((d:ℝ)*(1-ρ^2)^2) := by
  let s:=1-ρ^2
  let J (u:UnitSphere d):ℝ:=(D_rho ρ ⟪u.1,v.1⟫_ℝ)^(-((d:ℝ)/2)-1)
  let I (u:UnitSphere d):ℝ:=sphereInverseMass d ρ ⟪u.1,v.1⟫_ℝ
  have hs:0<s:=by unfold s;nlinarith
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hI:Integrable I (sphereProb d):=sphereProb_integrable_cont (by omega)
    (sphereZonalPower_cont hρ.le hρ1 _ v)
  have hJ:Integrable J (sphereProb d):=sphereProb_integrable_cont (by omega)
    (sphereZonalPower_cont hρ.le hρ1 _ v)
  have he:∀ u:UnitSphere d,2*ρ*sphereInverseMassDr d ρ ⟪u.1,v.1⟫_ℝ =
      (d:ℝ)*(s*J u-I u) := by
    intro u
    have hD:=D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)
    have hDJ : D_rho ρ ⟪u.1,v.1⟫_ℝ * J u=I u:=by
      unfold J I sphereInverseMass
      calc
        _ = (D_rho ρ ⟪u.1,v.1⟫_ℝ)^(1+(-((d:ℝ)/2)-1)) := by
          rw [Real.rpow_add hD,Real.rpow_one]
        _ = _ := by rw [show 1+(-((d:ℝ)/2)-1)= -((d:ℝ)/2) by ring]
    unfold sphereInverseMassDr
    change 2*ρ*((d:ℝ)*(⟪u.1,v.1⟫_ℝ-ρ)*J u)=_
    rw [←hDJ]
    unfold s D_rho
    ring
  have hInt: (∫ u:UnitSphere d,2*ρ*sphereInverseMassDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
      ∫ u:UnitSphere d,(d:ℝ)*(s*J u-I u) ∂sphereProb d :=
    integral_congr_ae (Eventually.of_forall he)
  rw [integral_const_mul,integral_const_mul,integral_sub (hJ.const_mul _) hI,integral_const_mul,
    sphereInverseMass_integral_deriv hd hρ hρ1 v] at hInt
  change 2*ρ*(2*ρ/s^2)=(d:ℝ)*(s*(∫ u,J u ∂sphereProb d)-(∫ u,I u ∂sphereProb d)) at hInt
  have h0:(∫ u,I u ∂sphereProb d)=s⁻¹:=sphereInverseMass_integral hd hρ hρ1 v
  rw [h0] at hInt
  have hP : ∀ u:UnitSphere d,sphereInverseMoment d ρ ⟪u.1,v.1⟫_ℝ=s*J u := by
    intro u
    have hD:=D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)
    unfold sphereInverseMoment spherePoissonScalar J s
    rw [Real.rpow_sub hD,Real.rpow_one,Real.rpow_neg hD.le]
    ring
  simp_rw [hP,integral_const_mul]
  change s*(∫ u,J u ∂sphereProb d)=s⁻¹+4*ρ^2/((d:ℝ)*s^2)
  have heq : s*(∫ u,J u ∂sphereProb d)-s⁻¹ = (2*ρ*(2*ρ/s^2))/(d:ℝ) :=
    (eq_div_iff hdR.ne').mpr (by rw [mul_comm];exact hInt.symm)
  have heq2 : (2*ρ*(2*ρ/s^2))/(d:ℝ)=4*ρ^2/((d:ℝ)*s^2) :=by
    field_simp [hs.ne',hdR.ne']
    ring
  rw [heq2] at heq
  linarith

#print axioms spherePoisson_inverse_moment
end
end R248.Actual
