import R248.ActualSphereGreenRegular
import R248.ActualSphereParamIntegral
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereInner_radial_scaling {d:ℕ} (hd:1≤d) {δ:ℝ} (hδ:0<δ):
    δ^(d-1)*(δ^2)^((2-(d:ℝ))/2)=δ := by
  rw [←Real.rpow_natCast δ (d-1),←Real.rpow_natCast δ 2,←Real.rpow_mul hδ.le,
    ←Real.rpow_add hδ]
  rw [Nat.cast_sub hd]
  norm_num
  rw [show (d:ℝ)-1+2*((2-(d:ℝ))/2)=1 by ring,Real.rpow_one]

lemma sphereInner_deriv_scaling {d:ℕ} (hd:1≤d) {δ:ℝ} (hδ:0<δ):
    δ^(d-1)*((δ^2)^((2-(d:ℝ))/2-1)*δ)=1 := by
  calc
    _ = δ^((d-1:ℕ):ℝ)*(δ^(2*((2-(d:ℝ))/2-1))*δ^(1:ℝ)) := by
      rw [Real.rpow_one,Real.rpow_mul hδ.le,Real.rpow_natCast δ (d-1)]
      norm_num
    _ = _ := by
      rw [←Real.rpow_add hδ,←Real.rpow_add hδ,Nat.cast_sub hd]
      norm_num
      rw [show (d:ℝ)+2*((2-(d:ℝ))/2-1)=0 by ring,Real.rpow_zero]

lemma sphereGreenReg_inner_point {d:ℕ} (hd:1≤d) {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (hδ:0<δ) (u v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H):
    let a:=spherePole ρ v
    let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
    let x:=a+δ • u.1
    δ^(d-1)*⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) x⟫_ℝ =
      (2-(d:ℝ))*H x-δ*fderiv ℝ H x u.1-
      ρ^(2-(d:ℝ))*δ^(d-1)*⟪u.1,sphereGreenField H K x⟫_ℝ := by
  dsimp only
  let a:=spherePole ρ v
  let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
  let x:=a+δ • u.1
  let p:ℝ:=2-(d:ℝ)
  have hx:x-a=δ • u.1:=by simp [x]
  have hn:‖x-a‖=δ := by rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos hδ,sphere_unit_norm,mul_one]
  have hne:x≠a := by
    intro h
    rw [h,sub_self,norm_zero] at hn
    linarith
  have hK:=sphereRegPower_contDiff (sphereKelvinPole ρ v) p
    (sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)) 2
  have he:sphereGreenReg ρ δ v =ᶠ[𝓝 x] fun y=>sphereRadialPower a p y-ρ^p*K y := by
    filter_upwards [sphereRegPower_eq_nhds p hδ (a:=a) (x:=x) (by rw [hn];linarith)] with y hy
    simp [sphereGreenReg,a,p,K,hy]
  change δ^(d-1)*⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) x⟫_ℝ =
    p*H x-δ*fderiv ℝ H x u.1-ρ^p*δ^(d-1)*⟪u.1,sphereGreenField H K x⟫_ℝ
  rw [sphereGreenField_flux,sphereGreenField_flux,he.eq_of_nhds,he.fderiv_eq]
  have hF: HasFDerivAt (fun y=>sphereRadialPower a p y-ρ^p*K y)
      (fderiv ℝ (sphereRadialPower a p) x-ρ^p • fderiv ℝ K x) x :=
    ((sphereRadialPower_contDiffAt hne p 1).differentiableAt le_rfl).hasFDerivAt.sub
      ((hK.differentiable (by norm_num) x).hasFDerivAt.const_mul _)
  rw [hF.fderiv]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [sphereRadialPower_partial_inner hne,hn,hx,real_inner_smul_left,real_inner_self_eq_norm_sq,
    sphere_unit_norm u,one_pow,mul_one]
  unfold sphereRadialPower
  rw [hn]
  have h1:=sphereInner_radial_scaling hd hδ
  have h2:=sphereInner_deriv_scaling hd hδ
  change δ^(d-1)*(H x*(p*(δ^2)^(p/2-1)*δ-ρ^p*fderiv ℝ K x u.1)-
    ((δ^2)^(p/2)-ρ^p*K x)*fderiv ℝ H x u.1) =
    p*H x-δ*fderiv ℝ H x u.1-ρ^p*δ^(d-1)*(H x*fderiv ℝ K x u.1-K x*fderiv ℝ H x u.1)
  calc
    _ = p*H x*(δ^(d-1)*((δ^2)^(p/2-1)*δ))-
      (δ^(d-1)*(δ^2)^(p/2))*fderiv ℝ H x u.1-
      ρ^p*δ^(d-1)*(H x*fderiv ℝ K x u.1-K x*fderiv ℝ H x u.1) := by ring
    _ = _ := by rw [h1,h2,mul_one]

lemma sphereGreenReg_inner_integral {d:ℕ} (hd:1≤d) {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (hδ:0<δ) (v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H):
    let a:=spherePole ρ v
    let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
    δ^(d-1)*(∫ u:UnitSphere d,⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) (a+δ • u.1)⟫_ℝ ∂sphereSurface d) =
      (2-(d:ℝ))*(∫ u:UnitSphere d,H (a+δ • u.1) ∂sphereSurface d)-
      δ*(∫ u:UnitSphere d,⟪u.1,sphereGradient H (a+δ • u.1)⟫_ℝ ∂sphereSurface d)-
      ρ^(2-(d:ℝ))*δ^(d-1)*(∫ u:UnitSphere d,⟪u.1,sphereGreenField H K (a+δ • u.1)⟫_ℝ ∂sphereSurface d) := by
  dsimp only
  let a:=spherePole ρ v
  let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
  have hK:=sphereRegPower_contDiff (sphereKelvinPole ρ v) (2-(d:ℝ))
    (sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)) 2
  have hG:Continuous (sphereGradient H) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGradient_contDiffAt hH.contDiffAt (show 1+1≤(2:WithTop ℕ∞) by norm_num)).continuousAt)
  have hF:Continuous (sphereGreenField H K) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGreenField_contDiffAt hH.contDiffAt hK.contDiffAt).continuousAt)
  let z : UnitSphere d→Space d:=fun u=>a+δ • u.1
  have hz:Continuous z:=continuous_const.add (continuous_const.smul continuous_subtype_val)
  have h1:Continuous (fun u:UnitSphere d=>H (z u)):=hH.continuous.comp hz
  have h2:Continuous (fun u:UnitSphere d=>⟪u.1,sphereGradient H (z u)⟫_ℝ):=
    continuous_subtype_val.inner (hG.comp hz)
  have h3:Continuous (fun u:UnitSphere d=>⟪u.1,sphereGreenField H K (z u)⟫_ℝ):=
    continuous_subtype_val.inner (hF.comp hz)
  simp_rw [←integral_const_mul]
  rw [←integral_sub (sphere_integrable_cont (continuous_const.mul h1))
      (sphere_integrable_cont (continuous_const.mul h2)),
    ←integral_sub (sphere_integrable_cont ((continuous_const.mul h1).sub (continuous_const.mul h2)))
      (sphere_integrable_cont (continuous_const.mul h3))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have hp:=sphereGreenReg_inner_point hd hρ hρ1 hδ u v hH
  dsimp only at hp
  rw [sphere_fderiv_inner,real_inner_comm u.1 (sphereGradient H _)] at hp
  exact hp

#print axioms sphereGreenReg_inner_point
#print axioms sphereGreenReg_inner_integral
end
end R248.Actual
