import R248.ActualSphereAngularError
import R248.ActualSphereLatitude
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

lemma sphereAngular_shell_mass {d:ℕ} (hd:3≤d) {ρ ω:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hω:1≤ω)
    (hlo:1/(2000*ω^2)≤1-ρ) (hhi:1-ρ≤3/(1000*ω^2)) (hdh:1/(d:ℝ)≤1-ρ):
    4*ω≤sphereAngularA d ρ ∧ sphereAngularA d ρ≤50*ω ∧
      sphereAngularA d ρ-sphereTau d 1 ρ≤(3/10:ℝ)/ω :=by
  let h:=1-ρ
  let A:=sphereAngularA d ρ
  have hh:0<h:=sub_pos.mpr hρ1
  have hω0:0<ω:=by linarith
  have hω2:0<ω^2:=sq_pos_of_pos hω0
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hU:=sphereAngularA_upper (show 2≤d by omega) hρ.le hρ1
  have hL:=sphereAngularA_lower (show 2≤d by omega) hρ.le hρ1
  have hGap:=sphereAngular_gap_bound (show 2≤d by omega) hρ.le hρ1
  have hS:0<1-ρ^2+2/(d:ℝ):=by
    have hρsq:ρ^2<1:=by nlinarith
    linarith [show 0<2/(d:ℝ) by positivity]
  have hSle:1-ρ^2+2/(d:ℝ)≤4*h:=by
    have hρsq:0≤(1-ρ)^2:=sq_nonneg _
    have htwo:2/(d:ℝ)≤2*h:=by
      rw [←mul_one_div]
      exact mul_le_mul_of_nonneg_left hdh (by norm_num)
    have hquad:1-ρ^2≤2*h:=by unfold h;nlinarith
    linarith
  have hM:Real.sqrt (1-ρ^2+2/(d:ℝ))≤1/(8*ω) :=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _≤4*h:=hSle
      _≤4*(3/(1000*ω^2)):=mul_le_mul_of_nonneg_left hhi (by norm_num)
      _≤(1/(8*ω))^2:=by
        rw [←mul_div_assoc,div_pow,mul_pow]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        norm_num
        nlinarith [sq_nonneg ω]
  have hlow:4*ω≤A:=by
    change 4*ω≤sphereAngularA d ρ
    apply le_trans _ hL
    rw [Real.rpow_neg hS.le,←Real.sqrt_eq_rpow]
    have hp:=Real.sqrt_pos.mpr hS
    apply (le_mul_inv_iff₀ hp).mpr
    calc
      _≤4*ω*(1/(8*ω)):=mul_le_mul_of_nonneg_left hM (by positivity)
      _=1/2:=by field_simp [hω0.ne'];ring
  have hr:1/(50*ω)≤Real.sqrt h:=by
    apply (Real.le_sqrt (by positivity) hh.le).mpr
    calc
      _≤1/(2000*ω^2):=by
        rw [div_pow,mul_pow]
        gcongr <;> norm_num
      _≤_:=hlo
  have hupper: h^(-(1/2:ℝ))≤50*ω:=by
    rw [Real.rpow_neg hh.le,←Real.sqrt_eq_rpow]
    apply (inv_le_comm₀ (Real.sqrt_pos.mpr hh) (by positivity)).mpr
    simpa [one_div] using hr
  have hUp:A≤50*ω:=hU.trans hupper
  have hgap:A-sphereTau d 1 ρ≤(3/10:ℝ)/ω:=by
    calc
      _≤h^(-(1/2:ℝ))*(h+1/(d:ℝ)):=hGap
      _≤50*ω*(2*h):=mul_le_mul hupper (by linarith [hdh]) (by positivity) (by positivity)
      _≤50*ω*(2*(3/(1000*ω^2))):=by gcongr
      _=(3/10:ℝ)/ω:=by field_simp [hω0.ne'];ring
  exact ⟨hlow,hUp,hgap⟩

lemma sphereAngular_shell_B {d:ℕ} (hd:3≤d) {ρ ω:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hω:1≤ω)
    (hlo:1/(2000*ω^2)≤1-ρ) (hhi:1-ρ≤3/(1000*ω^2)) (hdh:1/(d:ℝ)≤1-ρ)
    (i j:Fin d) (hij:i≠j):
    3*ω≤sphereAngularB ω ρ i j ∧ sphereAngularB ω ρ i j≤50*ω :=by
  obtain ⟨hA0,hA1,hGap⟩:=sphereAngular_shell_mass hd hρ hρ1 hω hlo hhi hdh
  have hB0:=sphereAngularB_lower hd hρ hρ1 ω i j hij
  have hB1:=sphereAngularB_le hd hρ hρ1 ω i j
  have hω0:0<ω:=by linarith
  have hdR:(3:ℝ)≤d:=by exact_mod_cast hd
  have hcoef:0≤1+ω^2*(d:ℝ)/((d:ℝ)-1):=by
    have hdR1:0<(d:ℝ)-1:=by linarith
    positivity
  have hfr: (d:ℝ)/((d:ℝ)-1)≤2:=by rw [div_le_iff₀ (by linarith)];linarith
  have hGB:(1+ω^2*(d:ℝ)/((d:ℝ)-1))*(sphereAngularA d ρ-sphereTau d 1 ρ)≤ω :=by
    calc
      _≤(1+ω^2*(d:ℝ)/((d:ℝ)-1))*((3/10:ℝ)/ω):=mul_le_mul_of_nonneg_left hGap hcoef
      _≤(3*ω^2)*((3/10:ℝ)/ω):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_div_assoc]
        nlinarith [mul_le_mul_of_nonneg_left hfr (sq_nonneg ω)]
      _=(9/10:ℝ)*ω:=by field_simp [hω0.ne'];ring
      _≤_:=by linarith
  exact ⟨by linarith,hB1.trans hA1⟩

lemma sphereAngular_shell_Dz {d:ℕ} (hd:32≤d) {ρ ω z:ℝ}
    (hρ:0<ρ) (hρ1:ρ<1) (hω:1≤ω) (hz:|z|≤4)
    (hlo:1/(2000*ω^2)≤1-ρ) (hhi:1-ρ≤3/(1000*ω^2)) (hdh:1/(d:ℝ)≤1-ρ)
    (i j:Fin d) (hij:i≠j):
    |sphereAngularDz ω ρ i j z+ω*sphereAngularB ω ρ i j*Real.sin (ω*z)| ≤
      2*ω+1200*ω^3/Real.sqrt (d:ℝ) :=by
  obtain ⟨hA0,hA1,hGap⟩:=sphereAngular_shell_mass (by omega) hρ hρ1 hω hlo hhi hdh
  have hdR:(32:ℝ)≤d:=by exact_mod_cast hd
  have hz2:z^2≤16:=by nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have hz0:0<(d:ℝ)-z^2:=by linarith
  let R:=Real.sqrt (d:ℝ)
  let r:=Real.sqrt ((d:ℝ)-z^2)
  have hR:0<R:=Real.sqrt_pos.mpr (by linarith)
  have hr:0<r:=Real.sqrt_pos.mpr hz0
  have hRs:R^2=(d:ℝ):=Real.sq_sqrt (by linarith)
  have hrs:r^2=(d:ℝ)-z^2:=Real.sq_sqrt hz0.le
  have hrle:r≤R:=Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
  have hrlo:R/2≤r:=by
    apply (sq_le_sq₀ (by positivity) hr.le).mp
    nlinarith
  have hdiff:|r-R|≤16/R :=by
    rw [abs_of_nonpos (sub_nonpos.mpr hrle)]
    apply (le_div_iff₀ hR).mpr
    have he:(R-r)*(R+r)=z^2:=by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hrle) hr.le]
  have hratio:|z| /r≤8/R :=by
    apply (div_le_div_iff₀ hr hR).mpr
    nlinarith [mul_le_mul_of_nonneg_right hz hR.le]
  have h:=sphereAngularDz_error (by omega) hρ hρ1 hz0 ω i j hij
  rw [abs_of_nonneg (by linarith:0≤ω)] at h
  have hω0:0<ω:=by linarith
  have hGap0:0≤sphereAngularA d ρ-sphereTau d 1 ρ:=by
    rw [←sphereAngular_weight_gap (by omega) hρ hρ1 j]
    apply integral_nonneg
    intro u
    exact mul_nonneg (sub_nonneg.mpr (abs_le.mp (sphere_coord_abs_le j u)).2)
      (sphereAngularMeasureWeight_pos hρ.le hρ1 j u).le
  calc
    _≤_:=h
    _≤ω*(ω*4*((3/10:ℝ)/ω)+(ω*(16/R)+8/R)*(50*ω)):=by
      apply mul_le_mul_of_nonneg_left _ hω0.le
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hz hω0.le) hGap hGap0 (by positivity)
      · apply mul_le_mul _ _ (by linarith) (by positivity)
        · exact add_le_add (mul_le_mul_of_nonneg_left hdiff hω0.le) hratio
        · exact hA1
    _≤_:=by
      change ω*(ω*4*((3/10:ℝ)/ω)+(ω*(16/R)+8/R)*(50*ω))≤2*ω+1200*ω^3/R
      calc
        _=(6/5:ℝ)*ω+800*ω^3/R+400*ω^2/R:=by field_simp [hω0.ne',hR.ne'];ring
        _≤2*ω+800*ω^3/R+400*ω^3/R:=by
          have hpow:ω^2≤ω^3:=by nlinarith [mul_nonneg (sub_nonneg.mpr hω) (sq_nonneg ω)]
          gcongr <;> linarith
        _=_:=by ring

lemma sphereAngular_shell_radial {d:ℕ} (hd:3≤d) {ρ ω:ℝ}
    (hρ:0<ρ) (hρ1:ρ<1) (hω:1≤ω) (hlo:1/(2000*ω^2)≤1-ρ) (hdh:1/(d:ℝ)≤1-ρ)
    (v:UnitSphere d) (i:Fin d):
    |∫ u:UnitSphere d,Real.cos (ω*Real.sqrt (d:ℝ)*u.1 i)*
      spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d|≤6000*Real.sqrt (d:ℝ)*ω^2 :=by
  let R:=Real.sqrt (d:ℝ)
  have hS:0<1-ρ^2:=by nlinarith
  have hgap:1/(d:ℝ)≤1-ρ^2:=hdh.trans (by nlinarith)
  have hK:Continuous (fun u:UnitSphere d=>spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ):=
    (continuous_const.mul ((continuous_subtype_val.inner continuous_const).sub continuous_const)).mul
      (sphereZonalPower_cont hρ.le hρ1 _ v)
  have hf:Continuous (fun u:UnitSphere d=>Real.cos (ω*R*u.1 i)):=
    Real.continuous_cos.comp (continuous_const.mul (sphere_coord_cont i))
  have hω0:0<ω:=by linarith
  calc
    _≤∫ u:UnitSphere d,|Real.cos (ω*R*u.1 i)*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ| ∂sphereProb d:=by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=sphereProb d)
        (fun u:UnitSphere d=>Real.cos (ω*R*u.1 i)*spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ)
    _≤∫ u:UnitSphere d,|spherePotentialDr d ρ ⟪u.1,v.1⟫_ℝ| ∂sphereProb d:=by
      apply integral_mono (sphereProb_integrable_cont (by omega) (hf.mul hK).abs)
        (sphereProb_integrable_cont (by omega) hK.abs)
      intro u
      dsimp only
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _)
    _≤3*R/(1-ρ^2):=spherePotentialRadial_L1 hd hρ hρ1 hgap v
    _≤6000*R*ω^2:=by
      have hh:1/(2000*ω^2)≤1-ρ^2:=hlo.trans (by nlinarith)
      have hInv: (1-ρ^2)⁻¹≤2000*ω^2:=(inv_le_comm₀ hS (by positivity)).mpr (by simpa [one_div] using hh)
      rw [div_eq_mul_inv]
      nlinarith [mul_le_mul_of_nonneg_left hInv (by positivity:0≤3*R)]
      
#print axioms sphereAngular_shell_mass
#print axioms sphereAngular_shell_B
#print axioms sphereAngular_shell_Dz
#print axioms sphereAngular_shell_radial
end
end R248.Actual
