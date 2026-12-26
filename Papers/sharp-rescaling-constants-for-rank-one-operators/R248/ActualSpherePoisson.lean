import R248.ActualSphereGreenInner
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

/-- The classical Poisson integral on the actual Euclidean sphere reproduces
genuine everywhere C² harmonic functions. The proof derives Green's identity
by actual volume integration and a smooth inner-pole cutoff; no reproduction
or spectral hypothesis is passed as an assumption. -/
theorem spherePoisson_reproduces_pos {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H)
    (hHL:∀ x,sphereLaplacian H x=0):
    (∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
      H (spherePole ρ v) := by
  let a:=spherePole ρ v
  let p:ℝ:=2-(d:ℝ)
  let K:=sphereRegPower (sphereKelvinPole ρ v) p (ρ⁻¹-1)
  let δ (n:ℕ):ℝ:=((1-ρ)/2)*fluxEps n
  have hδ0:∀ n,0<δ n:=fun n=>mul_pos (by linarith) (fluxEps_pos n)
  have hδ1:∀ n,δ n<1-ρ:=by
    intro n
    have h:=mul_le_mul_of_nonneg_left (fluxEps_le_one n) (by linarith:0≤(1-ρ)/2)
    simp only [mul_one] at h
    dsimp [δ]
    linarith
  have hδt:Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds.mul fluxEps_tendsto : 
      Tendsto (fun n=>((1-ρ)/2)*fluxEps n) atTop (𝓝 (((1-ρ)/2)*0)))
  have hK:=sphereRegPower_contDiff (sphereKelvinPole ρ v) p
    (sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)) 2
  have hG:Continuous (sphereGradient H) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGradient_contDiffAt hH.contDiffAt
      (show 1+1≤(2:WithTop ℕ∞) by norm_num)).continuousAt)
  have hF:Continuous (sphereGreenField H K) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGreenField_contDiffAt hH.contDiffAt hK.contDiffAt).continuousAt)
  let A (r:ℝ):ℝ:=∫ u:UnitSphere d,H (a+r • u.1) ∂sphereSurface d
  let B (r:ℝ):ℝ:=∫ u:UnitSphere d,⟪u.1,sphereGradient H (a+r • u.1)⟫_ℝ ∂sphereSurface d
  let C (r:ℝ):ℝ:=∫ u:UnitSphere d,⟪u.1,sphereGreenField H K (a+r • u.1)⟫_ℝ ∂sphereSurface d
  have hA:Continuous A:=sphereAngular_scalar_cont hH.continuous a
  have hB:Continuous B:=sphereAngular_vector_cont hG a
  have hC:Continuous C:=sphereAngular_vector_cont hF a
  have hT:Tendsto (fun n=>p*A (δ n)-δ n*B (δ n)-ρ^p*(δ n)^(d-1)*C (δ n))
      atTop (𝓝 (p*(H a*sphereArea d))) := by
    have hA0 : A 0=H a*sphereArea d:=by
      unfold A sphereArea
      simp only [zero_smul,add_zero,integral_const,smul_eq_mul]
      ring
    have hpow:Tendsto (fun n=>(δ n)^(d-1)) atTop (𝓝 0):=by
      have h:=hδt.pow (d-1)
      rw [zero_pow (by omega:d-1≠0)] at h
      exact h
    have ht:=(((tendsto_const_nhds : Tendsto (fun _:ℕ=>p) atTop (𝓝 p)).mul (hA.continuousAt.tendsto.comp hδt)).sub
      (hδt.mul (hB.continuousAt.tendsto.comp hδt))).sub
      (((tendsto_const_nhds : Tendsto (fun _:ℕ=>ρ^p) atTop (𝓝 (ρ^p))).mul hpow).mul (hC.continuousAt.tendsto.comp hδt))
    have he : p * A 0 - 0 * B 0 - ρ ^ p * 0 * C 0 = p * (H a*sphereArea d):=by rw [hA0];ring
    rw [he] at ht
    exact ht
  have heq:∀ n,p*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereSurface d) =
      p*A (δ n)-δ n*B (δ n)-ρ^p*(δ n)^(d-1)*C (δ n) := by
    intro n
    rw [sphereGreenReg_nested_flux (by omega) hρ hρ1 (hδ0 n) (hδ1 n) v hH hHL]
    exact sphereGreenReg_inner_integral (by omega) hρ hρ1 (hδ0 n) v hH
  have hm : p*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereSurface d) =
      p*(H a*sphereArea d) :=
    tendsto_nhds_unique tendsto_const_nhds (hT.congr (fun n=>(heq n).symm))
  have hp:p≠0:=by
    have h:(3:ℝ)≤d:=by exact_mod_cast hd
    dsimp [p];linarith
  rw [sphereSurface_integral_eq (by omega)] at hm
  have ha0:0<sphereArea d:=sphereArea_pos (by omega)
  apply mul_left_cancel₀ (mul_ne_zero hp ha0.ne')
  calc
    _ = p*(sphereArea d*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)):=by ring
    _ = p*(H a*sphereArea d):=hm
    _ = _ := by ring

#print axioms spherePoisson_reproduces_pos
end
end R248.Actual
