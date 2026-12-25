import R248.ActualSphereAngularMoment
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

def sphereAngularB {d:ℕ} (ω ρ:ℝ) (i j:Fin d):ℝ:=
  ∫ u:UnitSphere d,u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*
    sphereAngularMeasureWeight ρ j u ∂sphereProb d

lemma sphereAngularB_le {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (ω:ℝ) (i j:Fin d):
    sphereAngularB ω ρ i j≤sphereAngularA d ρ :=by
  unfold sphereAngularB
  rw [←sphereAngular_weight_mass hd hρ hρ1 j]
  have hw:=sphereAngularMeasureWeight_cont hρ.le hρ1 j
  have hf:Continuous (fun u:UnitSphere d=>u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)) :=
    (sphere_coord_cont j).mul (Real.continuous_cos.comp (continuous_const.mul (sphere_coord_cont i)))
  apply integral_mono (sphereProb_integrable_cont (by omega) (hf.mul hw))
    (sphereProb_integrable_cont (by omega) hw)
  intro u
  have hu:|u.1 j|≤1:=sphere_coord_abs_le j u
  have hp:u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)≤1 :=by
    calc
      _≤|u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)|:=le_abs_self _
      _≤1:=by rw [abs_mul];exact mul_le_one₀ hu (abs_nonneg _) (Real.abs_cos_le_one _)
  exact (mul_le_mul_of_nonneg_right hp (sphereAngularMeasureWeight_pos hρ.le hρ1 j u).le).trans_eq (one_mul _)

lemma sphereAngularB_lower {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (ω:ℝ) (i j:Fin d) (hij:i≠j):
    sphereAngularA d ρ-(1+(ω^2*(d:ℝ))/((d:ℝ)-1))*(sphereAngularA d ρ-sphereTau d 1 ρ) ≤
      sphereAngularB ω ρ i j :=by
  let A:=sphereAngularA d ρ
  let G:=A-sphereTau d 1 ρ
  let W:=sphereAngularMeasureWeight ρ j
  let Z (u:UnitSphere d):ℝ:=ω*Real.sqrt (d:ℝ)*u.1 i
  have hw:=sphereAngularMeasureWeight_cont hρ.le hρ1 j
  have hZ:Continuous Z:=continuous_const.mul (sphere_coord_cont i)
  have hP:∀ u,0≤W u:=fun u=>(sphereAngularMeasureWeight_pos hρ.le hρ1 j u).le
  have h1:Integrable (fun u:UnitSphere d=>u.1 j*Real.cos (Z u)*W u) (sphereProb d):=
    sphereProb_integrable_cont (by omega) (((sphere_coord_cont j).mul (Real.continuous_cos.comp hZ)).mul hw)
  have h2:Integrable (fun u:UnitSphere d=>(u.1 i)^2*W u) (sphereProb d):=
    sphereProb_integrable_cont (by omega) (((sphere_coord_cont i).pow 2).mul hw)
  have h3:Integrable (fun u:UnitSphere d=>u.1 j*W u) (sphereProb d):=
    sphereProb_integrable_cont (by omega) ((sphere_coord_cont j).mul hw)
  let c:=ω^2*(d:ℝ)/2
  have hc:0≤c:=by unfold c;positivity
  have he:∀ u:UnitSphere d,u.1 j*W u-c*((u.1 i)^2*W u)≤u.1 j*Real.cos (Z u)*W u :=by
    intro u
    have hu:=abs_le.mp (sphere_coord_abs_le j u)
    have hcos:1-Real.cos (Z u)≤(Z u)^2/2:=by
      linarith [(show 1-(Z u)^2/2≤Real.cos (Z u) from Real.one_sub_sq_div_two_le_cos)]
    have hnon:0≤1-Real.cos (Z u):=by linarith [Real.cos_le_one (Z u)]
    have hh:u.1 j*(1-Real.cos (Z u))≤(Z u)^2/2:=
      (mul_le_mul_of_nonneg_right hu.2 hnon).trans (by simpa using hcos)
    have hZ2:(Z u)^2/2=c*(u.1 i)^2 :=by
      unfold Z c
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      ring
    rw [hZ2] at hh
    have h:=mul_le_mul_of_nonneg_right hh (hP u)
    linarith
  have hlow:(∫ u:UnitSphere d,u.1 j*W u-c*((u.1 i)^2*W u) ∂sphereProb d)≤
      sphereAngularB ω ρ i j:=integral_mono (h3.sub (h2.const_mul _)) h1 he
  rw [integral_sub h3 (h2.const_mul _),integral_const_mul,sphereAngular_weight_first hd hρ hρ1 j] at hlow
  have hT:=sphereAngular_transverse_bound hd hρ hρ1 j i hij
  have ht:=mul_le_mul_of_nonneg_left hT hc
  change A-(1+(ω^2*(d:ℝ))/((d:ℝ)-1))*G≤_
  change c*(∫ u:UnitSphere d,(u.1 i)^2*W u ∂sphereProb d)≤c*(2*G/((d:ℝ)-1)) at ht
  have heq:c*(2*G/((d:ℝ)-1))=(ω^2*(d:ℝ))/((d:ℝ)-1)*G:=by
    unfold c
    ring
  rw [heq] at ht
  dsimp [A,G] at *
  linarith

lemma sphereAngularB_eq_potential {d:ℕ} (ω ρ:ℝ) (i j:Fin d):
    sphereAngularB ω ρ i j=
      spherePotentialOp ρ (fun u=>u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)) (sphereAxisUnit j) :=by
  simp only [sphereAngularB,spherePotentialOp,sphereAngularMeasureWeight,sphereAxisUnit_inner]

/-- The coefficient varies in radial parameter at the same actual
dimension-sensitive rate as the potential derivative. -/
lemma sphereAngularB_hasDeriv {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (ω:ℝ) (i j:Fin d):
    ∃ D:ℝ, HasDerivAt (fun r=>sphereAngularB ω r i j) D ρ ∧
      (1/(d:ℝ)≤1-ρ^2→|D|≤3*Real.sqrt (d:ℝ)/(1-ρ^2)) :=by
  let f:UnitSphere d→ℝ:=fun u=>u.1 j*Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)
  let v:=sphereAxisUnit j
  have hf:Continuous f:=(sphere_coord_cont j).mul (Real.continuous_cos.comp (continuous_const.mul (sphere_coord_cont i)))
  let D:=∫ u:UnitSphere d,f u*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d
  refine ⟨D,?_,?_⟩
  · have h:=spherePotentialIntegral_hasDeriv (by omega) hρ hρ1 hf v
    have he:(fun r=>sphereAngularB ω r i j)=(fun r=>∫ u:UnitSphere d,f u*spherePotentialScalar d r ⟪u.1,v.1⟫_ℝ ∂sphereProb d):=
      funext (fun r=>sphereAngularB_eq_potential ω r i j)
    rw [he]
    exact h
  · intro hgap
    calc
      |D|≤∫ u:UnitSphere d,|f u*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ| ∂sphereProb d:=by
        unfold D
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ:=sphereProb d) (fun u=>f u*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ)
      _≤∫ u:UnitSphere d,|spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ| ∂sphereProb d:=by
        have hc:Continuous (fun u:UnitSphere d=>spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ):=
          (continuous_const.mul ((continuous_subtype_val.inner continuous_const).sub continuous_const)).mul
            (sphereZonalPower_cont hρ.le hρ1 _ v)
        apply integral_mono (sphereProb_integrable_cont (by omega) (hf.mul hc).abs)
          (sphereProb_integrable_cont (by omega) hc.abs)
        intro u
        dsimp only
        rw [abs_mul]
        have hab:|f u|≤1:=by
          unfold f
          rw [abs_mul]
          exact mul_le_one₀ (sphere_coord_abs_le j u) (abs_nonneg _) (Real.abs_cos_le_one _)
        exact (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans_eq (one_mul _)
      _≤_:=spherePotentialRadial_L1 hd hρ hρ1 hgap v

#print axioms sphereAngularB_lower
#print axioms sphereAngularB_hasDeriv
end
end R248.Actual
