import R248.ActualSphereInverseMoment
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereIntegral_CS_pos {d:ℕ} (hd:0<d) {f g:UnitSphere d→ℝ}
    (hf:Continuous f) (hg:Continuous g)
    (hA:0<∫ u,f u^2 ∂sphereProb d) (hB:0<∫ u,g u^2 ∂sphereProb d):
    (∫ u,f u*g u ∂sphereProb d)≤
      Real.sqrt ((∫ u,f u^2 ∂sphereProb d)*(∫ u,g u^2 ∂sphereProb d)) := by
  let A:=∫ u,f u^2 ∂sphereProb d
  let B:=∫ u,g u^2 ∂sphereProb d
  let C:=∫ u,f u*g u ∂sphereProb d
  let c:=Real.sqrt (B/A)
  have hA0:0<A:=hA
  have hB0:0<B:=hB
  have hc:0<c:=Real.sqrt_pos.mpr (div_pos hB0 hA0)
  have hcs:c^2=B/A:=Real.sq_sqrt (div_nonneg hB0.le hA0.le)
  have hi1:Integrable (fun u=>c^2*f u^2) (sphereProb d):=
    sphereProb_integrable_cont hd (continuous_const.mul (hf.pow 2))
  have hi2:Integrable (fun u=>2*c*(f u*g u)) (sphereProb d):=
    sphereProb_integrable_cont hd (continuous_const.mul (hf.mul hg))
  have hi3:Integrable (fun u=>g u^2) (sphereProb d):=
    sphereProb_integrable_cont hd (hg.pow 2)
  have hnon:0≤∫ u,(c*f u-g u)^2 ∂sphereProb d:=integral_nonneg (fun _=>sq_nonneg _)
  have he:(∫ u,(c*f u-g u)^2 ∂sphereProb d)=c^2*A-2*c*C+B:=by
    calc
      _=∫ u,c^2*f u^2-2*c*(f u*g u)+g u^2 ∂sphereProb d:=
        integral_congr_ae (Eventually.of_forall (fun _=>by ring))
      _=_:=by
        have ha:=integral_add (hi1.sub hi2) hi3
        have hb:=integral_sub hi1 hi2
        rw [show (∫ u,c^2*f u^2-2*c*(f u*g u)+g u^2 ∂sphereProb d)=
          (∫ u,c^2*f u^2-2*c*(f u*g u) ∂sphereProb d)+(∫ u,g u^2 ∂sphereProb d) from ha,
          show (∫ u,c^2*f u^2-2*c*(f u*g u) ∂sphereProb d)=
          (∫ u,c^2*f u^2 ∂sphereProb d)-(∫ u,2*c*(f u*g u) ∂sphereProb d) from hb,
          integral_const_mul,integral_const_mul]
  rw [he,hcs,div_mul_cancel₀ _ hA0.ne'] at hnon
  have hcb : c*Real.sqrt (A*B)=B:=by
    apply (sq_eq_sq₀ (mul_nonneg hc.le (Real.sqrt_nonneg _)) hB0.le).mp
    rw [mul_pow,hcs,Real.sq_sqrt (mul_nonneg hA0.le hB0.le)]
    field_simp [hA0.ne']
    ring
  change C≤Real.sqrt (A*B)
  apply le_of_mul_le_mul_left (a:=c) _ hc
  rw [hcb]
  linarith

lemma spherePoissonKernel_pos {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    (u v:UnitSphere d):0<spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ := by
  unfold spherePoissonScalar
  exact div_pos (by nlinarith) (Real.rpow_pos_of_pos (D_rho_pos hρ hρ1 (sphereInner_abs_le u v)) _)

lemma spherePotentialRadial_L1 {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (hgap:1/(d:ℝ)≤1-ρ^2) (v:UnitSphere d):
    (∫ u:UnitSphere d,|spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ| ∂sphereProb d)
      ≤ 3*Real.sqrt (d:ℝ)/(1-ρ^2) := by
  let s:=1-ρ^2
  let t (u:UnitSphere d):ℝ:=⟪u.1,v.1⟫_ℝ
  let D (u:UnitSphere d):ℝ:=D_rho ρ (t u)
  let P (u:UnitSphere d):ℝ:=spherePoissonScalar d ρ (t u)
  let f (u:UnitSphere d):ℝ:=|t u-ρ| *Real.sqrt (P u)
  let g (u:UnitSphere d):ℝ:=Real.sqrt (P u/D u)
  have hs:0<s:=by unfold s;nlinarith
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hD:∀ u,0<D u:=fun u=>D_rho_pos hρ.le hρ1 (sphereInner_abs_le u v)
  have hP:∀ u,0<P u:=fun u=>spherePoissonKernel_pos hρ.le hρ1 u v
  have hPc:Continuous P:=spherePoissonKernel_cont hρ.le hρ1 v
  have htc:Continuous t:=continuous_subtype_val.inner continuous_const
  have hDc:Continuous D:=by unfold D D_rho;fun_prop
  have hf:Continuous f:=((htc.sub continuous_const).abs).mul hPc.sqrt
  have hg:Continuous g:=(hPc.div hDc (fun u=>(hD u).ne')).sqrt
  have hf2 : (∫ u,f u^2 ∂sphereProb d)=s/(d:ℝ) :=by
    rw [←spherePoisson_variance hd hρ hρ1 v]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    dsimp only [f]
    rw [mul_pow,sq_abs,Real.sq_sqrt (hP u).le]
  have hg2 : (∫ u,g u^2 ∂sphereProb d)=s⁻¹+4*ρ^2/((d:ℝ)*s^2) :=by
    rw [←spherePoisson_inverse_moment hd hρ hρ1 v]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    change (Real.sqrt (P u/D u))^2=_
    rw [Real.sq_sqrt (div_nonneg (hP u).le (hD u).le)]
    rfl
  have hcs:=sphereIntegral_CS_pos (by omega) hf hg (by rw [hf2];positivity) (by rw [hg2];positivity)
  rw [hf2,hg2] at hcs
  have hbound:(s/(d:ℝ))*(s⁻¹+4*ρ^2/((d:ℝ)*s^2))≤5/(d:ℝ) := by
    have hds:1≤(d:ℝ)*s:=(div_le_iff₀ hdR).mp hgap |>.trans_eq (mul_comm _ _)
    have hρsq:ρ^2≤1:=by nlinarith
    have hh:4*ρ^2≤4*((d:ℝ)*s):=by linarith
    calc
      _=1/(d:ℝ)+4*ρ^2/((d:ℝ)*(d:ℝ)*s):=by field_simp [hdR.ne',hs.ne'];ring
      _≤1/(d:ℝ)+4/(d:ℝ):=by
        gcongr
        · nlinarith
        · nlinarith [mul_le_mul_of_nonneg_left hds hdR.le]
      _=5/(d:ℝ):=by ring
  have hroot:Real.sqrt ((s/(d:ℝ))*(s⁻¹+4*ρ^2/((d:ℝ)*s^2)))≤3/Real.sqrt (d:ℝ) := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    calc
      _≤5/(d:ℝ):=hbound
      _≤(3/Real.sqrt (d:ℝ))^2:=by
        rw [div_pow,Real.sq_sqrt hdR.le]
        gcongr
        norm_num
  have he : ∀ u,|spherePotentialDr d ρ (t u)|=((d:ℝ)-1)/s*(f u*g u) :=by
    intro u
    have hdn:0≤(d:ℝ)-1:=by exact sub_nonneg.mpr (by exact_mod_cast (show 1≤d by omega))
    unfold spherePotentialDr f g
    rw [abs_mul,abs_mul,abs_of_nonneg hdn,abs_of_pos (Real.rpow_pos_of_pos (hD u) _)]
    have hpw:Real.sqrt (P u)*Real.sqrt (P u/D u)=P u*(D u)^(-(1/2:ℝ)) :=by
      rw [Real.sqrt_div (hP u).le,←mul_div_assoc,Real.mul_self_sqrt (hP u).le,Real.sqrt_eq_rpow,
        Real.rpow_neg (hD u).le,div_eq_mul_inv]
    rw [mul_assoc (|t u-ρ|),hpw]
    change ((d:ℝ)-1)*|t u-ρ| *(D u)^(-((d:ℝ)+1)/2) =
      ((d:ℝ)-1)/s*(|t u-ρ| *((s/(D u)^((d:ℝ)/2))*(D u)^(-(1/2:ℝ))))
    rw [div_eq_mul_inv s,←Real.rpow_neg (hD u).le]
    rw [show (D u)^(-((d:ℝ)+1)/2)=(D u)^(-((d:ℝ)/2))*(D u)^(-(1/2:ℝ)) by
      rw [←Real.rpow_add (hD u)];congr 1;ring]
    field_simp [hs.ne']
    ring
  change (∫ u,|spherePotentialDr d ρ (t u)| ∂sphereProb d)≤3*Real.sqrt (d:ℝ)/s
  simp_rw [he,integral_const_mul]
  have hc0:0≤((d:ℝ)-1)/s:=div_nonneg (by linarith [show (3:ℝ)≤d by exact_mod_cast hd]) hs.le
  calc
    _≤((d:ℝ)-1)/s*(3/Real.sqrt (d:ℝ)):=mul_le_mul_of_nonneg_left (hcs.trans hroot) hc0
    _≤_:=by
      have hsd:=Real.sq_sqrt hdR.le
      have h1:0<Real.sqrt (d:ℝ):=Real.sqrt_pos.mpr hdR
      calc
        _≤(d:ℝ)/s*(3/Real.sqrt (d:ℝ)):=by gcongr;linarith
        _=3*Real.sqrt (d:ℝ)/s:=by
          field_simp [h1.ne',hs.ne']
          nlinarith

#print axioms spherePotentialRadial_L1
end
end R248.Actual
