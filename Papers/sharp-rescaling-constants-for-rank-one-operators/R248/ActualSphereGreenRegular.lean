import R248.ActualSphereKelvin
import R248.ActualSphereFluxCenter
import R248.ActualSphereLaplacianLinear
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereGreenReg {d:ℕ} (ρ δ:ℝ) (v:UnitSphere d) (x:Space d):ℝ :=
  sphereRegPower (spherePole ρ v) (2-(d:ℝ)) δ x-
    ρ^(2-(d:ℝ))*sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1) x

lemma sphereGreenReg_contDiff {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (v:UnitSphere d):ContDiff ℝ 2 (sphereGreenReg ρ δ v) := by
  have hgap:0<ρ⁻¹-1:=sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)
  exact (sphereRegPower_contDiff _ _ hδ 2).sub
    (contDiff_const.mul (sphereRegPower_contDiff _ _ hgap 2))

lemma sphereGreenReg_div_free {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (v:UnitSphere d) {x:Space d} (hx:‖x‖<1) (ha:δ≤‖x-spherePole ρ v‖) :
    sphereLaplacian (sphereGreenReg ρ δ v) x=0 := by
  have hgap:0<ρ⁻¹-1:=sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)
  have hb: (ρ⁻¹-1)/2 < ‖x-sphereKelvinPole ρ v‖ := by
    have ht:=norm_sub_norm_le (sphereKelvinPole ρ v) x
    rw [norm_sub_rev,sphereKelvinPole_norm hρ] at ht
    linarith
  unfold sphereGreenReg
  rw [sphereLaplacian_sub (sphereRegPower_contDiff _ _ hδ 2)
      (contDiff_const.mul (sphereRegPower_contDiff _ _ hgap 2)),
    sphereLaplacian_const_mul (sphereRegPower_contDiff _ _ hgap 2),
    sphereRegFundamental_harmonic hδ (by linarith),sphereRegFundamental_harmonic hgap hb]
  ring

lemma sphereGreenReg_outer_eq {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (hδ1:δ<1-ρ) (u v:UnitSphere d):
    sphereGreenReg ρ δ v =ᶠ[𝓝 u.1] sphereKelvinGreen ρ v := by
  have hgap:0<ρ⁻¹-1:=sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)
  have ha : δ/2<‖u.1-spherePole ρ v‖ := by
    have ht:=norm_sub_norm_le u.1 (spherePole ρ v)
    rw [sphere_unit_norm u,spherePole_norm hρ] at ht
    linarith
  have hb : (ρ⁻¹-1)/2<‖u.1-sphereKelvinPole ρ v‖ := by
    have ht:=norm_sub_norm_le (sphereKelvinPole ρ v) u.1
    rw [norm_sub_rev,sphere_unit_norm u,sphereKelvinPole_norm hρ] at ht
    linarith
  filter_upwards [sphereRegPower_eq_nhds (2-(d:ℝ)) hδ ha,
    sphereRegPower_eq_nhds (2-(d:ℝ)) hgap hb] with x h1 h2
  simp [sphereGreenReg,sphereKelvinGreen,h1,h2]

lemma sphereGreenReg_outer_flux {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (hδ1:δ<1-ρ) (u v:UnitSphere d) (H:Space d→ℝ):
    ⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) u.1⟫_ℝ =
    (2-(d:ℝ))*H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ := by
  have he:=sphereGreenReg_outer_eq hρ hρ1 hδ hδ1 u v
  rw [sphereGreenField_flux,he.eq_of_nhds,he.fderiv_eq,
    sphereKelvinGreen_boundary_zero hρ hρ1,sphereKelvinGreen_normal_deriv hρ hρ1]
  ring

lemma sphereGreenReg_nested_flux {d:ℕ} (hd:0<d) {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (hδ:0<δ) (hδ1:δ<1-ρ) (v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H)
    (hHL:∀ x,sphereLaplacian H x=0):
    (2-(d:ℝ))*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereSurface d) =
      δ^(d-1)*(∫ u:UnitSphere d,⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v)
        (spherePole ρ v+δ • u.1)⟫_ℝ ∂sphereSurface d) := by
  have hG:=sphereGreenReg_contDiff hρ hρ1 hδ v
  have hF:ContDiff ℝ 1 (sphereGreenField H (sphereGreenReg ρ δ v)) :=
    contDiff_iff_contDiffAt.mpr (fun _=>sphereGreenField_contDiffAt hH.contDiffAt hG.contDiffAt)
  have hsub:ball (spherePole ρ v) δ⊆ball (0:Space d) 1 := by
    intro x hx
    rw [mem_ball,dist_eq_norm] at hx
    rw [mem_ball,dist_zero_right]
    have ht:=norm_add_le (x-spherePole ρ v) (spherePole ρ v)
    rw [sub_add_cancel,spherePole_norm hρ] at ht
    linarith
  have hzero:∀ x∈ball (0:Space d) 1 \ ball (spherePole ρ v) δ,
      sphereDivergence (sphereGreenField H (sphereGreenReg ρ δ v)) x=0 := by
    intro x hx
    rw [sphereGreenField_divergence hH.contDiffAt hG.contDiffAt,hHL x]
    rw [sphereGreenReg_div_free hρ hρ1 hδ v
      (by simpa [mem_ball,dist_zero_right] using hx.1)
      (le_of_not_gt (by simpa [mem_ball,dist_eq_norm] using hx.2))]
    ring
  have h:=sphere_nested_flux hd zero_lt_one hδ hF (spherePole ρ v) hsub hzero
  rw [one_pow,one_mul] at h
  rw [←h]
  unfold sphereFluxAngular
  simp_rw [one_smul,sphereGreenReg_outer_flux hρ hρ1 hδ hδ1]
  simp_rw [mul_assoc,integral_const_mul]

#print axioms sphereGreenReg_nested_flux
end
end R248.Actual
