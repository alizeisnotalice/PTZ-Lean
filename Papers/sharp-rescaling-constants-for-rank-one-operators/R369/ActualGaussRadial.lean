import R369.ActualGaussProjection
import R356.ActualGammaAsymptotic
import R369.Constants
namespace R369.Actual
open R248.Actual R356.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

def gaussExpectedNorm (d:ℕ):ℝ:=∫ x:Space d,‖x‖ ∂gaussCoeff d

def gaussRadialMass (d:ℕ):ℝ:=∫ r in Ioi (0:ℝ),r^(d-1)*sphereGaussRadial d r
def gaussRadialFirst (d:ℕ):ℝ:=∫ r in Ioi (0:ℝ),r^(d-1)*sphereGaussRadial d r*r

lemma gaussDensity_mul_integrable {d:ℕ} {f:Space d→ℝ} (hI:Integrable f (gaussCoeff d)):
    Integrable (fun x=>sphereGauss d x*f x):=by
  have H:Integrable (fun x=>((ENNReal.ofReal (sphereGauss d x)).toReal) • f x):=
    (integrable_withDensity_iff_integrable_smul' (gaussCoeff_density_measurable d).ennreal_ofReal
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))).mp hI
  exact H.congr (Eventually.of_forall (fun x=>by
    change (ENNReal.ofReal (sphereGauss d x)).toReal • f x=sphereGauss d x*f x
    rw [smul_eq_mul,ENNReal.toReal_ofReal (gaussCoeff_density_nonneg d x)]))

lemma gauss_hom_polar_factor {d:ℕ} (hd:0<d) {f:Space d→ℝ}
    (hI:Integrable f (gaussCoeff d))
    (hHom:∀ (r:ℝ),0<r→∀ x:Space d,f (r • x)=r*f x):
    (∫ x,f x ∂gaussCoeff d)=(gaussRadialFirst d*sphereArea d)*(∫ u:UnitSphere d,f u.1 ∂sphereProb d):=by
  rw [gaussNorm_integral_density,sphere_polar_integral_radial_first hd (gaussDensity_mul_integrable hI)]
  let M:=∫ u:UnitSphere d,f u.1 ∂sphereProb d
  have hE (r:ℝ) (hr:0<r): (r^(d-1)*(∫ u:UnitSphere d,sphereGauss d (r • u.1)*f (r • u.1) ∂sphereSurface d))=
      (r^(d-1)*sphereGaussRadial d r*r)*(sphereArea d*M):=by
    simp_rw [sphereGauss_eq_radial,norm_smul,Real.norm_eq_abs,abs_of_pos hr,sphere_unit_norm,mul_one,hHom r hr,←mul_assoc]
    rw [integral_const_mul,sphereSurface_integral_eq hd]
    unfold M
    ring
  calc
    _=∫ r in Ioi (0:ℝ),(r^(d-1)*sphereGaussRadial d r*r)*(sphereArea d*M):=
      setIntegral_congr_fun measurableSet_Ioi (fun r hr=>hE r hr)
    _=_:=by rw [integral_mul_const];unfold gaussRadialFirst M;ring

lemma gaussExpectedNorm_factor {d:ℕ} (hd:0<d):
    gaussExpectedNorm d=gaussRadialFirst d*sphereArea d:=by
  have H:=gauss_hom_polar_factor hd (gaussCoeff_norm_integrable d)
    (fun r hr x=>by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr])
  unfold gaussExpectedNorm
  rw [H]
  simp_rw [sphere_unit_norm,integral_const,Measure.real,sphereProb_univ hd,ENNReal.toReal_one,one_smul,mul_one]

theorem gauss_hom_expectation {d:ℕ} (hd:0<d) {f:Space d→ℝ}
    (hI:Integrable f (gaussCoeff d)) (hHom:∀ r:ℝ,0<r→∀ x:Space d,f (r • x)=r*f x):
    (∫ x,f x ∂gaussCoeff d)=gaussExpectedNorm d*(∫ u:UnitSphere d,f u.1 ∂sphereProb d):=by
  rw [gauss_hom_polar_factor hd hI hHom,←gaussExpectedNorm_factor hd]

lemma gaussRadialMass_eq {d:ℕ} (hd:0<d):
    gaussRadialMass d=(2*Real.pi)^(-(d:ℝ)/2)*(∫ r in Ioi (0:ℝ),r^(d-1)*Real.exp (-r^2/2)):=by
  unfold gaussRadialMass sphereGaussRadial
  simp_rw [show ∀ r:ℝ,r^(d-1)*((2*Real.pi)^(-(d:ℝ)/2)*Real.exp (-r^2/2))=
    (2*Real.pi)^(-(d:ℝ)/2)*(r^(d-1)*Real.exp (-r^2/2)) from fun r=>by ring]
  rw [integral_const_mul]

lemma gaussRadialFirst_eq {d:ℕ} (hd:0<d):
    gaussRadialFirst d=(2*Real.pi)^(-(d:ℝ)/2)*(∫ r in Ioi (0:ℝ),r^d*Real.exp (-r^2/2)):=by
  unfold gaussRadialFirst sphereGaussRadial
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have he:r^(d-1)*r=r^d:=by rw [←pow_succ,show d-1+1=d by omega]
  change r^(d-1)*((2*Real.pi)^(-(d:ℝ)/2)*Real.exp (-r^2/2))*r= (2*Real.pi)^(-(d:ℝ)/2)*(r^d*Real.exp (-r^2/2))
  calc _=(2*Real.pi)^(-(d:ℝ)/2)*((r^(d-1)*r)*Real.exp (-r^2/2)):=by ring
    _=_:=by rw [he]

theorem gaussExpectedNorm_gamma {d:ℕ} (hd:0<d):
    gaussExpectedNorm d=Real.sqrt 2*Real.Gamma (((d:ℝ)+1)/2)/Real.Gamma ((d:ℝ)/2):=by
  have hM:gaussRadialMass d*sphereArea d=1:=sphereGauss_radial_normalization hd
  rw [gaussRadialMass_eq hd,radial_normal_integral,Nat.cast_sub (by omega:1≤d),Nat.cast_one,
    show ((d:ℝ)-1+1)/2=(d:ℝ)/2 by ring] at hM
  rw [gaussExpectedNorm_factor hd,gaussRadialFirst_eq hd,radial_normal_integral]
  have hID:(1/2:ℝ)^(-(((d:ℝ)+1)/2))=(1/2:ℝ)^(-((d:ℝ)/2))*Real.sqrt 2:=by
    rw [show -(((d:ℝ)+1)/2)= -((d:ℝ)/2)+(-1/2) by ring,Real.rpow_add (by norm_num:0<(1/2:ℝ))]
    congr 1
    rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg (by norm_num:0≤(1/2:ℝ)),
      ←Real.inv_rpow (by norm_num:0≤(1/2:ℝ)),show (1/2:ℝ)⁻¹=2 by norm_num,Real.sqrt_eq_rpow]

  rw [hID]
  have hG:Real.Gamma ((d:ℝ)/2)≠0:=(Real.Gamma_pos_of_pos (by positivity)).ne'
  apply (eq_div_iff hG).mpr
  calc
    _=((2*Real.pi)^(-(d:ℝ)/2)*((1/2:ℝ)*(1/2:ℝ)^(-((d:ℝ)/2))*Real.Gamma ((d:ℝ)/2))*sphereArea d)*
        (Real.sqrt 2*Real.Gamma (((d:ℝ)+1)/2)):=by ring
    _=_:=by rw [hM,one_mul]

lemma gaussExpectedNorm_pos {d:ℕ} (hd:0<d):0<gaussExpectedNorm d:=by
  rw [gaussExpectedNorm_gamma hd]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.Gamma_pos_of_pos (by positivity))) (Real.Gamma_pos_of_pos (by positivity))

end
end R369.Actual
