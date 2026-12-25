import R248.ActualSphereRegularization
import R248.ActualSphereBeta
namespace R248.Actual
open Set Filter
open R248.SphereBetaAlgebra
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

def spherePole {d:ℕ} (ρ:ℝ) (v:UnitSphere d):Space d:=ρ • v.1
def sphereKelvinPole {d:ℕ} (ρ:ℝ) (v:UnitSphere d):Space d:=ρ⁻¹ • v.1
def sphereKelvinGreen {d:ℕ} (ρ:ℝ) (v:UnitSphere d) (x:Space d):ℝ :=
  sphereRadialPower (spherePole ρ v) (2-(d:ℝ)) x-
    ρ^(2-(d:ℝ))*sphereRadialPower (sphereKelvinPole ρ v) (2-(d:ℝ)) x

lemma spherePole_norm {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (v:UnitSphere d):
    ‖spherePole ρ v‖=ρ := by simp [spherePole,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm v]
lemma sphereKelvinPole_norm {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (v:UnitSphere d):
    ‖sphereKelvinPole ρ v‖=ρ⁻¹ := by simp [sphereKelvinPole,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm v]
lemma spherePole_ne {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    u.1≠spherePole ρ v := by
  intro h
  have hh:=congrArg norm h
  rw [sphere_unit_norm u,spherePole_norm hρ] at hh
  linarith
lemma sphereKelvinPole_ne {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    u.1≠sphereKelvinPole ρ v := by
  intro h
  have hh:=congrArg norm h
  rw [sphere_unit_norm u,sphereKelvinPole_norm hρ] at hh
  have hlt : 1<ρ⁻¹ := (one_lt_inv₀ hρ).mpr hρ1
  linarith
lemma spherePole_dist_sq {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (u v:UnitSphere d):
    ‖u.1-spherePole ρ v‖^2=D_rho ρ ⟪u.1,v.1⟫_ℝ := by
  rw [norm_sub_sq_real,sphere_unit_norm u,spherePole_norm hρ]
  unfold spherePole D_rho
  rw [real_inner_smul_right]
  ring
lemma sphereKelvinPole_dist_sq {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (u v:UnitSphere d):
    ‖u.1-sphereKelvinPole ρ v‖^2 = D_rho ρ ⟪u.1,v.1⟫_ℝ/ρ^2 := by
  rw [norm_sub_sq_real,sphere_unit_norm u,sphereKelvinPole_norm hρ]
  unfold sphereKelvinPole D_rho
  rw [real_inner_smul_right]
  field_simp [hρ.ne']
  ring
lemma sphereInner_abs_le {d:ℕ} (u v:UnitSphere d):
    |⟪u.1,v.1⟫_ℝ|≤1 := by
  simpa [sphere_unit_norm u,sphere_unit_norm v] using abs_real_inner_le_norm u.1 v.1

lemma sphereKelvin_power_cancel {ρ D p:ℝ} (hρ:0<ρ) (hD:0<D):
    ρ^p*(D/ρ^2)^(p/2)=D^(p/2) := by
  rw [Real.div_rpow hD.le (sq_nonneg ρ),←Real.rpow_natCast ρ 2,←Real.rpow_mul hρ.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)*(p/2)=p by ring]
  field_simp [(Real.rpow_pos_of_pos hρ p).ne']
lemma sphereKelvin_derivative_power {ρ D p:ℝ} (hρ:0<ρ) (hD:0<D):
    ρ^p*(D/ρ^2)^(p/2-1)=ρ^2*D^(p/2-1) := by
  rw [Real.div_rpow hD.le (sq_nonneg ρ),←Real.rpow_natCast ρ 2,←Real.rpow_mul hρ.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)*(p/2-1)=p-2 by ring,Real.rpow_sub hρ]
  field_simp [(Real.rpow_pos_of_pos hρ p).ne',hρ.ne']
  ring

lemma sphereKelvinGreen_contDiffAt {d:ℕ} {ρ:ℝ} (v:UnitSphere d) (x:Space d)
    (ha:x≠spherePole ρ v) (hb:x≠sphereKelvinPole ρ v) (n:WithTop ℕ∞):
    ContDiffAt ℝ n (sphereKelvinGreen ρ v) x :=
  (sphereRadialPower_contDiffAt ha _ n).sub (contDiffAt_const.mul (sphereRadialPower_contDiffAt hb _ n))

lemma sphereKelvinGreen_boundary_zero {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    sphereKelvinGreen ρ v u.1=0 := by
  unfold sphereKelvinGreen sphereRadialPower
  rw [spherePole_dist_sq hρ,sphereKelvinPole_dist_sq hρ]
  rw [sphereKelvin_power_cancel hρ (D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)),sub_self]

lemma sphereRadialPower_partial_inner {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (v:Space d):
    fderiv ℝ (sphereRadialPower a p) x v =
      p*(‖x-a‖^2)^(p/2-1)*⟪x-a,v⟫_ℝ := by
  rw [sphere_fderiv_inner,sphereGradient_radialPower hx,real_inner_smul_left]

lemma sphereKelvinGreen_normal_deriv {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (u v:UnitSphere d):
    fderiv ℝ (sphereKelvinGreen ρ v) u.1 u.1 =
      (2-(d:ℝ))*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ := by
  unfold sphereKelvinGreen
  have ha:=spherePole_ne hρ hρ1 u v
  have hb:=sphereKelvinPole_ne hρ hρ1 u v
  have h1 := (sphereRadialPower_contDiffAt ha (2-(d:ℝ)) 1).differentiableAt le_rfl
  have h2 := (sphereRadialPower_contDiffAt hb (2-(d:ℝ)) 1).differentiableAt le_rfl
  rw [(h1.hasFDerivAt.sub (h2.hasFDerivAt.const_mul (ρ^(2-(d:ℝ))))).fderiv]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [sphereRadialPower_partial_inner ha,sphereRadialPower_partial_inner hb,
    spherePole_dist_sq hρ,sphereKelvinPole_dist_sq hρ]
  let D:=D_rho ρ ⟪u.1,v.1⟫_ℝ
  have hD:0<D:=D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)
  have hpow:=sphereKelvin_derivative_power (p:=2-(d:ℝ)) hρ hD
  have hA : ⟪u.1-spherePole ρ v,u.1⟫_ℝ=1-ρ*⟪u.1,v.1⟫_ℝ := by
    unfold spherePole
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm v.1 u.1,
      real_inner_self_eq_norm_sq,sphere_unit_norm u,one_pow]
  have hB : ⟪u.1-sphereKelvinPole ρ v,u.1⟫_ℝ=1-ρ⁻¹*⟪u.1,v.1⟫_ℝ := by
    unfold sphereKelvinPole
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm v.1 u.1,
      real_inner_self_eq_norm_sq,sphere_unit_norm u,one_pow]
  rw [hA,hB]
  change (2-(d:ℝ))*D^((2-(d:ℝ))/2-1)*(1-ρ*⟪u.1,v.1⟫_ℝ)-
    ρ^(2-(d:ℝ))*((2-(d:ℝ))*(D/ρ^2)^((2-(d:ℝ))/2-1)*(1-ρ⁻¹*⟪u.1,v.1⟫_ℝ)) =
    (2-(d:ℝ))*((1-ρ^2)/D^((d:ℝ)/2))
  rw [show ρ^(2-(d:ℝ))*((2-(d:ℝ))*(D/ρ^2)^((2-(d:ℝ))/2-1)*(1-ρ⁻¹*⟪u.1,v.1⟫_ℝ))=
    ((2-(d:ℝ))*(ρ^(2-(d:ℝ))*(D/ρ^2 )^((2-(d:ℝ))/2-1)))*(1-ρ⁻¹*⟪u.1,v.1⟫_ℝ) by ring,hpow,
    show (2-(d:ℝ))/2-1= -((d:ℝ)/2) by ring,Real.rpow_neg hD.le]
  field_simp [hρ.ne',(Real.rpow_pos_of_pos hD ((d:ℝ)/2)).ne']
  ring

#print axioms sphereKelvinGreen_boundary_zero
#print axioms sphereKelvinGreen_normal_deriv
end
end R248.Actual
