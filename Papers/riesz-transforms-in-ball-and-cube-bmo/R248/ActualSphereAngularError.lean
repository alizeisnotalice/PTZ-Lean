import R248.ActualSphereAngularDerivative
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

lemma sphere_sin_lipschitz (a b:ℝ):|Real.sin a-Real.sin b|≤|a-b|:=by
  rw [Real.sin_sub_sin]
  simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  calc
    _≤2*|(a-b)/2| *1:=mul_le_mul
      (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num))
      (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _=_:=by rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))];ring

/-- Fully actual pointwise error in the frozen angular-frequency response.
The gap and mass are true beta moments; reflection is a genuine orthogonal
symmetry, and no independent-coordinate approximation is assumed. -/
theorem sphereAngularDz_error {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    {z:ℝ} (hz:0<(d:ℝ)-z^2) (ω:ℝ) (i j:Fin d) (hij:i≠j):
    |sphereAngularDz ω ρ i j z+ω*sphereAngularB ω ρ i j*Real.sin (ω*z)| ≤
      |ω| *(|ω| *|z| *(sphereAngularA d ρ-sphereTau d 1 ρ)+
      (|ω| *|Real.sqrt ((d:ℝ)-z^2)-Real.sqrt (d:ℝ)|+|z| /Real.sqrt ((d:ℝ)-z^2))*sphereAngularA d ρ) :=by
  let W:=sphereAngularMeasureWeight ρ j
  let t (u:UnitSphere d):ℝ:=u.1 j
  let w (u:UnitSphere d):ℝ:=u.1 i
  let r:=Real.sqrt ((d:ℝ)-z^2)
  let R:=Real.sqrt (d:ℝ)
  let S (u:UnitSphere d):ℝ:=Real.sin (ω*(z*t u+r*w u))
  let S0 (u:UnitSphere d):ℝ:=Real.sin (ω*(z+R*w u))
  let E (u:UnitSphere d):ℝ:=(-ω)*(S u*(t u-z/r*w u)-S0 u*t u)*W u
  have hr:0<r:=Real.sqrt_pos.mpr hz
  have hw:=sphereAngularMeasureWeight_cont hρ.le hρ1 j
  have hW:∀ u,0≤W u:=fun u=>(sphereAngularMeasureWeight_pos hρ.le hρ1 j u).le
  have ht:=sphere_coord_cont j
  have hwi:=sphere_coord_cont i
  have hS:Continuous S:=Real.continuous_sin.comp (continuous_const.mul
    ((continuous_const.mul ht).add (continuous_const.mul hwi)))
  have hS0:Continuous S0:=Real.continuous_sin.comp (continuous_const.mul
    (continuous_const.add (continuous_const.mul hwi)))
  have hD:Continuous (fun u:UnitSphere d=>(-ω)*S u*(t u-z/r*w u)*W u):=
    ((continuous_const.mul hS).mul (ht.sub (continuous_const.mul hwi))).mul hw
  have hB:Continuous (fun u:UnitSphere d=>ω*(t u*S0 u*W u)):=
    continuous_const.mul ((ht.mul hS0).mul hw)
  have hE : Continuous E:=by unfold E;exact (continuous_const.mul
    ((hS.mul (ht.sub (continuous_const.mul hwi))).sub (hS0.mul ht))).mul hw
  have heq:
      sphereAngularDz ω ρ i j z+ω*sphereAngularB ω ρ i j*Real.sin (ω*z) =
        ∫ u,E u ∂sphereProb d :=by
    have hsin:=sphereAngular_sin_reflect hρ.le hρ1 ω z i j hij
    rw [mul_assoc ω,←hsin,←integral_const_mul]
    unfold sphereAngularDz
    have hsum:=integral_add (sphereProb_integrable_cont (by omega) hD) (sphereProb_integrable_cont (by omega) hB)
    calc
      _ = ∫ u:UnitSphere d,(-ω)*S u*(t u-z/r*w u)*W u+ω*(t u*S0 u*W u) ∂sphereProb d:=hsum.symm
      _=_:=integral_congr_ae (Eventually.of_forall (fun _=>by unfold E;ring))
  let c:=|ω| *|r-R|+|z| /r
  let G (u:UnitSphere d):ℝ:=|ω| *(|ω| *|z| *(1-t u)*W u+c*W u)
  have hc:0≤c:=by unfold c;positivity
  have hG:Continuous G:=continuous_const.mul
    (((continuous_const.mul (continuous_const.sub ht)).mul hw).add (continuous_const.mul hw))
  have hpoint:∀ u:UnitSphere d,|E u|≤G u :=by
    intro u
    have htab:|t u|≤1:=sphere_coord_abs_le j u
    have hwab:|w u|≤1:=sphere_coord_abs_le i u
    have ht1:0≤1-t u:=sub_nonneg.mpr (abs_le.mp htab).2
    have hphase:|S u-S0 u|≤|ω| *(|z| *(1-t u)+|r-R|) :=by
      unfold S S0
      calc
        _≤|ω*(z*t u+r*w u)-ω*(z+R*w u)|:=sphere_sin_lipschitz _ _
        _=|ω*(z*(t u-1)+(r-R)*w u)|:=by congr 1;ring
        _≤|ω| *(|z*(t u-1)|+|(r-R)*w u|):=by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
        _≤_:=by
          rw [abs_mul,abs_mul,abs_of_nonpos (by linarith: t u-1≤0)]
          gcongr
          · linarith
          · exact (mul_le_mul_of_nonneg_left hwab (abs_nonneg _)).trans_eq (mul_one _)
    have hsin:|S u|≤1:=Real.abs_sin_le_one _
    have hinner:|S u*(t u-z/r*w u)-S0 u*t u|≤|ω| *(|z| *(1-t u)+|r-R|)+|z| /r :=by
      rw [show S u*(t u-z/r*w u)-S0 u*t u=(S u-S0 u)*t u-S u*(z/r*w u) by ring]
      calc
        _≤|(S u-S0 u)*t u|+|S u*(z/r*w u)|:=abs_sub _ _
        _≤_:=by
          rw [abs_mul,abs_mul,abs_mul,abs_div,abs_of_pos hr]
          have hA:|S u-S0 u| *|t u|≤|ω| *(|z| *(1-t u)+|r-R|):=
            (mul_le_mul_of_nonneg_left htab (abs_nonneg _)).trans (by simpa using hphase)
          have hB:|S u| *(|z| /r*|w u|)≤|z| /r:=by
            have hh:|z| /r*|w u|≤|z| /r:=by
              exact (mul_le_mul_of_nonneg_left hwab (by positivity)).trans_eq (mul_one _)
            exact (mul_le_mul_of_nonneg_right hsin (by positivity)).trans (by simpa using hh)
          linarith
    unfold E G c
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (hW u)]
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner (abs_nonneg ω)) (hW u)
    convert hh using 1 <;> ring
  rw [heq]
  calc
    _ ≤ ∫ u,|E u| ∂sphereProb d:=by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=sphereProb d) E
    _ ≤ ∫ u,G u ∂sphereProb d:=integral_mono (sphereProb_integrable_cont (by omega) hE.abs)
      (sphereProb_integrable_cont (by omega) hG) hpoint
    _ = _ :=by
      unfold G c
      rw [integral_const_mul,integral_add
        (sphereProb_integrable_cont (by omega) ((continuous_const.mul (continuous_const.sub ht)).mul hw))
        (sphereProb_integrable_cont (by omega) (continuous_const.mul hw))]
      simp_rw [mul_assoc (|ω| *|z|),integral_const_mul]
      change |ω| *(|ω| *|z| *(∫ u,(1-u.1 j)*sphereAngularMeasureWeight ρ j u ∂sphereProb d)+
        (|ω| *|r-R|+|z| /r)*(∫ u,sphereAngularMeasureWeight ρ j u ∂sphereProb d))=_
      rw [sphereAngular_weight_gap hd hρ hρ1,sphereAngular_weight_mass hd hρ hρ1]

#print axioms sphereAngularDz_error
end
end R248.Actual
