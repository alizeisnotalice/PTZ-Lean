import R248.ActualSpherePotential
import R248.ActualSphereParamDeriv
namespace R248.Actual
open Set Filter MeasureTheory Metric
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

def sphereBallPotential {d:ℕ} (f:UnitSphere d→ℝ) (x:Space d):ℝ:=
  ∫ u:UnitSphere d,f u*(‖u.1-x‖^2)^(-((d:ℝ)-1)/2) ∂sphereProb d
def sphereDerivativeKernel {d:ℕ} (ρ:ℝ) (u v:UnitSphere d):Space d :=
  (((d:ℝ)-1)*(D_rho ρ ⟪u.1,v.1⟫_ℝ)^(-((d:ℝ)+1)/2)) • (u.1-ρ • v.1)

lemma sphere_D_eq_norm {d:ℕ} (ρ:ℝ) (u v:UnitSphere d):
    D_rho ρ ⟪u.1,v.1⟫_ℝ=‖u.1-ρ • v.1‖^2 :=by
  unfold D_rho
  rw [norm_sub_sq_real,sphere_unit_norm,norm_smul,Real.norm_eq_abs,sphere_unit_norm,mul_one,sq_abs,real_inner_smul_right]
  ring
lemma sphereBallPotential_pole {d:ℕ} (ρ:ℝ) (f:UnitSphere d→ℝ) (v:UnitSphere d):
    sphereBallPotential f (ρ • v.1)=spherePotentialOp ρ f v :=by
  unfold sphereBallPotential spherePotentialOp spherePotentialScalar
  simp_rw [sphere_D_eq_norm]

lemma sphereBallPotential_point_line {d:ℕ} (u:UnitSphere d) {x q:Space d} {r:ℝ}
    (hr:‖x+r • q‖<1):
    HasDerivAt (fun t:ℝ=>(‖u.1-(x+t • q)‖^2)^(-((d:ℝ)-1)/2))
      (((d:ℝ)-1)*(‖u.1-(x+r • q)‖^2)^(-((d:ℝ)+1)/2)*
        ⟪q,u.1-(x+r • q)⟫_ℝ) r :=by
  have hn:0<‖u.1-(x+r • q)‖:=by
    have h:=norm_sub_norm_le u.1 (x+r • q)
    rw [sphere_unit_norm u] at h
    linarith
  have h1 : HasDerivAt (fun t:ℝ=>u.1-(x+t • q)) (-q) r:=by
    convert (hasDerivAt_const r u.1).sub
      ((hasDerivAt_const r x).add ((hasDerivAt_id r).smul_const q)) using 1 <;> simp
  have H:=h1.norm_sq.rpow_const (p:=-((d:ℝ)-1)/2) (Or.inl (pow_ne_zero 2 hn.ne'))
  convert H using 1
  have he:-((d:ℝ)-1)/2-1= -((d:ℝ)+1)/2:=by ring
  rw [he,inner_neg_right,real_inner_comm q]
  ring

lemma sphereBallPotential_line_hasDeriv {d:ℕ} (hd:0<d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    {f:UnitSphere d→ℝ} (hf:Continuous f) (v:UnitSphere d) (q:Space d):
    HasDerivAt (fun t:ℝ=>sphereBallPotential f (ρ • v.1+t • q))
      (∫ u:UnitSphere d,f u*⟪q,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d) 0 :=by
  let δ:ℝ:=(1-ρ)/(2*(‖q‖+1))
  have hδ:0<δ:=div_pos (sub_pos.mpr hρ1) (by positivity)
  let x:=ρ • v.1
  have hnorm:∀ t∈Icc (-δ) δ,‖x+t • q‖<1:=by
    intro t ht
    have h1:|t|≤δ:=abs_le.mpr ⟨ht.1,ht.2⟩
    have hn:=norm_add_le x (t • q)
    have hx:‖x‖=ρ:=by unfold x;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hρ,sphere_unit_norm,mul_one]
    rw [hx,norm_smul,Real.norm_eq_abs] at hn
    have hle:=mul_le_mul_of_nonneg_right h1 (norm_nonneg q)
    have he:δ*‖q‖≤(1-ρ)/2:=by
      unfold δ
      have hd:0<2*(‖q‖+1):=by positivity
      rw [div_mul_eq_mul_div,div_le_iff₀ hd]
      nlinarith [norm_nonneg q]
    linarith
  let F (t:ℝ) (u:UnitSphere d):ℝ:=f u*(‖u.1-(x+t • q)‖^2)^(-((d:ℝ)-1)/2)
  let G (t:ℝ) (u:UnitSphere d):ℝ:=f u*(((d:ℝ)-1)*(‖u.1-(x+t • q)‖^2)^(-((d:ℝ)+1)/2)*
    ⟪q,u.1-(x+t • q)⟫_ℝ)
  let K:Set (ℝ×UnitSphere d):=Icc (-δ) δ ×ˢ univ
  have hN:Continuous (fun p:ℝ×UnitSphere d=>‖p.2.1-(x+p.1 • q)‖^2):=by fun_prop
  have hn:∀ p∈K,0<‖p.2.1-(x+p.1 • q)‖^2:=by
    intro p hp
    have ht:=norm_sub_norm_le p.2.1 (x+p.1 • q)
    rw [sphere_unit_norm p.2] at ht
    have h:=hnorm p.1 hp.1
    apply sq_pos_of_pos
    linarith
  have hF:ContinuousOn (Function.uncurry F) K:=
    (hf.comp continuous_snd).continuousOn.mul (hN.continuousOn.rpow_const (fun p hp=>Or.inl (hn p hp).ne'))
  have hInner:Continuous (fun p:ℝ×UnitSphere d=>⟪q,p.2.1-(x+p.1 • q)⟫_ℝ):=by fun_prop
  have hG:ContinuousOn (Function.uncurry G) K:=
    (hf.comp continuous_snd).continuousOn.mul ((continuous_const.continuousOn.mul
      (hN.continuousOn.rpow_const (fun p hp=>Or.inl (hn p hp).ne'))).mul hInner.continuousOn)
  have hD:∀ r∈Icc (-δ) δ,∀ u,HasDerivAt (fun t=>F t u) (G r u) r:=by
    intro r hr u
    exact (sphereBallPotential_point_line u (hnorm r hr)).const_mul (f u)
  have H:=sphereParam_hasDeriv hd (show -δ<0 by linarith) hδ hF hG hD
  have he:(∫ u,G 0 u ∂sphereProb d)=∫ u:UnitSphere d,f u*⟪q,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d :=by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    dsimp only
    unfold G sphereDerivativeKernel x
    rw [zero_smul,add_zero,real_inner_smul_right,sphere_D_eq_norm]
  rw [he] at H
  exact H

#print axioms sphereBallPotential_line_hasDeriv
end
end R248.Actual
