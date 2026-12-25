import R248.ActualSphereBetaAlgebra
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
namespace R248.Actual
open MeasureTheory Set Real intervalIntegral
open R248.SphereBetaAlgebra
noncomputable section

def betaSphereDensity (d:ℕ) (v:ℝ) : ℝ := v^(((d:ℝ)-3)/2)*(1-v)^(-(1/2:ℝ))
def betaSphereMass (d:ℕ) : ℝ := ∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v

lemma betaSphereDensity_pos {d:ℕ} {v:ℝ} (hv:v∈Ioo 0 1): 0<betaSphereDensity d v := by
  unfold betaSphereDensity
  exact mul_pos (Real.rpow_pos_of_pos hv.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hv.2) _)

lemma betaSphereDensity_integrable {d:ℕ} (hd:2≤d) :
    IntegrableOn (betaSphereDensity d) (Ioo 0 1) := by
  -- Use the actual complex Euler beta integral on its convergence domain.
  let a:ℝ:=(d:ℝ)-1
  have ha:0<a:=by
    unfold a
    have h:(2:ℝ)≤d:=by exact_mod_cast hd
    linarith
  have hb := Complex.betaIntegral_convergent (u:=((a/2:ℝ):ℂ)) (v:=(1/2:ℂ))
    (by simpa using half_pos ha) (by norm_num)
  have hi : IntegrableOn (fun x:ℝ=>(x:ℂ)^(((a/2:ℝ):ℂ)-1)*(1-(x:ℂ))^((1/2:ℂ)-1))
      (Ioo 0 1) := hb.1.mono_set Ioo_subset_Ioc_self
  have hreal : IntegrableOn (fun x:ℝ=>Complex.reCLM ((x:ℂ)^(((a/2:ℝ):ℂ)-1)*(1-(x:ℂ))^((1/2:ℂ)-1))) (Ioo 0 1) := Complex.reCLM.integrable_comp hi
  apply hreal.congr_fun _ measurableSet_Ioo
  intro v hv
  have h1 : 0≤v:=hv.1.le
  have h2 : 0≤1-v:=by linarith [hv.2]
  change ((v:ℂ)^(((a/2:ℝ):ℂ)-1)*(1-(v:ℂ))^((1/2:ℂ)-1)).re=betaSphereDensity d v
  rw [show ((a/2:ℝ):ℂ)-1=((a/2-1:ℝ):ℂ) by push_cast;ring,
    show (1/2:ℂ)-1=((-(1/2):ℝ):ℂ) by norm_num,
    show (1-(v:ℂ))=((1-v:ℝ):ℂ) by push_cast;ring,
    ← Complex.ofReal_cpow h1,← Complex.ofReal_cpow h2,← Complex.ofReal_mul,Complex.ofReal_re]
  unfold betaSphereDensity a
  congr 2
  ring

lemma betaSphereMass_pos {d:ℕ} (hd:2≤d) : 0<betaSphereMass d := by
  unfold betaSphereMass
  have hnon : 0≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] betaSphereDensity d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv using (betaSphereDensity_pos hv).le
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnon (betaSphereDensity_integrable hd)]
  have hsub:Ioo (0:ℝ) 1 ⊆ Function.support (betaSphereDensity d) :=
    fun v hv=>(betaSphereDensity_pos hv).ne'
  have h : 0 < (volume.restrict (Ioo (0:ℝ) 1)) (Ioo 0 1) := by
    simp [Measure.restrict_apply,measurableSet_Ioo,Real.volume_Ioo]
  exact h.trans_le (measure_mono hsub)

lemma betaSub_strictAnti {ρ:ℝ} (hρ0:0≤ρ) (hρ1:ρ<1) :
    StrictAntiOn (z_sub ρ) (Ioo 0 1) := by
  intro v hv w hw h
  rw [z_sub_eq_expanded hv.1.ne',z_sub_eq_expanded hw.1.ne']
  have hρsq:ρ^2<1:=by nlinarith
  have hp:0<v*w:=mul_pos hv.1 hw.1
  have hlt:v*w<1:=by nlinarith [mul_lt_mul_of_pos_left hw.2 hv.1]
  have hprod:ρ^2*(v*w)<1:=by
    exact (mul_le_mul_of_nonneg_left hlt.le (sq_nonneg ρ)).trans_lt (by simpa using hρsq)
  have hdif : (v⁻¹-(1+ρ^2)+ρ^2*v)-(w⁻¹-(1+ρ^2)+ρ^2*w) =
      (w-v)*(1-ρ^2*v*w)/(v*w) := by field_simp [hv.1.ne',hw.1.ne'];ring
  have hpos:0<(w-v)*(1-ρ^2*v*w)/(v*w) := by
    have h1:0<1-ρ^2*v*w:=by rw [mul_assoc]; exact sub_pos.mpr hprod
    exact div_pos (mul_pos (sub_pos.mpr h) h1) hp
  linarith

lemma betaSub_image {ρ:ℝ} (hρ0:0≤ρ) (hρ1:ρ<1):
    z_sub ρ '' Ioo (0:ℝ) 1=Ioi (0:ℝ) := by
  apply Subset.antisymm
  · rintro y ⟨v,hv,rfl⟩
    exact z_sub_pos hρ0 hρ1 hv.1 hv.2
  · intro z hz
    change 0<z at hz
    let v:=1/(z+3)
    let w:=1-min (1/4:ℝ) (z/4)
    have hv0:0<v:=by unfold v;positivity
    have hv1:v<1/2:=by unfold v;rw [div_lt_iff₀ (by linarith:0<z+3)];linarith [hz]
    have hw0:1/2<w:=by unfold w;linarith [min_le_left (1/4:ℝ) (z/4)]
    have hw1:w<1:=by unfold w; have h:0<min (1/4:ℝ) (z/4):=lt_min (by norm_num) (by positivity);linarith
    have hvw:v≤w:=hv1.le.trans hw0.le
    have hzv:z<z_sub ρ v:=by
      rw [z_sub_eq_expanded hv0.ne']
      have hvi:v⁻¹=z+3:=by unfold v;field_simp
      rw [hvi]
      nlinarith [mul_nonneg (sq_nonneg ρ) hv0.le,show ρ^2<1 by nlinarith]
    have hzw:z_sub ρ w<z:=by
      unfold z_sub
      have hwpos:0<w:=(by norm_num : (0:ℝ)<1/2).trans hw0
      rw [div_lt_iff₀ hwpos]
      have h1:(1-w)*(1-ρ^2*w)≤1-w:=by
        have hh:0≤ρ^2*w:=mul_nonneg (sq_nonneg _) hwpos.le
        nlinarith [mul_nonneg (sub_nonneg.mpr hw1.le) hh]
      have h2:1-w≤z/4:=by unfold w;linarith [min_le_right (1/4:ℝ) (z/4)]
      have hzHalf : z/4<z*(1/2) := by linarith
      exact h1.trans_lt (h2.trans_lt (hzHalf.trans (mul_lt_mul_of_pos_left hw0 hz)))
    have hcont : ContinuousOn (z_sub ρ) (Icc v w) := by
      unfold z_sub
      exact (by fun_prop : ContinuousOn (fun x:ℝ=>(1-x)*(1-ρ^2*x)) (Icc v w)).div continuousOn_id
        (fun x hx=>ne_of_gt (hv0.trans_le hx.1))
    have hzrange : z∈Icc (z_sub ρ w) (z_sub ρ v) := ⟨hzw.le,hzv.le⟩
    obtain ⟨u,hu,huz⟩:=(intermediate_value_Icc' hvw hcont) hzrange
    exact ⟨u,⟨hv0.trans_le hu.1,hu.2.trans_lt hw1⟩,huz⟩

def betaKernel (d:ℕ) (D z:ℝ) : ℝ := z^(-(1/2:ℝ))/(D+z)^((d:ℝ)/2)
def spherePoissonScalar (d:ℕ) (ρ t:ℝ) : ℝ :=
  (1-ρ^2)/(D_rho ρ t)^((d:ℝ)/2)
def spherePotentialScalar (d:ℕ) (ρ t:ℝ) : ℝ :=
  (D_rho ρ t)^(-((d:ℝ)-1)/2)

lemma betaKernel_zero_scale (d:ℕ):
    (∫ z in Ioi (0:ℝ),betaKernel d 1 z)=betaSphereMass d := by
  rw [←betaSub_image (ρ:=0) (by norm_num) (by norm_num),
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun v hv=>(hasDerivAt_z_sub (ρ:=0) hv.1.ne').hasDerivWithinAt)
      ((betaSub_strictAnti (ρ:=0) (by norm_num) (by norm_num)).injOn)]
  unfold betaSphereMass
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have h:=mixture_integrand_factorization (d:=(d:ℝ)) (ρ:=0) (t:=0) (by norm_num) (by norm_num) hv.1 hv.2 (by norm_num)
  unfold betaKernel betaSphereDensity
  simp [D_rho] at h
  simp only [smul_eq_mul]
  convert h using 1 <;> ring

lemma betaKernel_scale (d:ℕ) {D:ℝ} (hD:0<D):
    (∫ z in Ioi (0:ℝ),betaKernel d D z) =
      D^(-((d:ℝ)-1)/2)*betaSphereMass d := by
  have himg : (fun y:ℝ=>D*y) '' Ioi 0 = Ioi 0 := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩;exact mul_pos hD hy
    · intro hz;exact ⟨z/D,div_pos hz hD,by field_simp⟩
  have hinj:InjOn (fun y:ℝ=>D*y) (Ioi 0) := fun x hx y hy h=>mul_left_cancel₀ hD.ne' h
  have hderiv (y:ℝ):HasDerivAt (fun x:ℝ=>D*x) D y := by simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul D
  rw [←himg,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y hy=>(hderiv y).hasDerivWithinAt) hinj,←betaKernel_zero_scale d]
  rw [←MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy0:0<y:=hy
  simp only [abs_of_pos hD,smul_eq_mul,betaKernel]
  rw [show D+D*y=D*(1+y) by ring,Real.mul_rpow hD.le hy0.le,Real.mul_rpow hD.le (by linarith)]
  have hpow:D*D^(-(1/2:ℝ))/D^((d:ℝ)/2)=D^(-((d:ℝ)-1)/2):=by
    calc
      _ = D^(1:ℝ)*D^(-(1/2:ℝ))/D^((d:ℝ)/2) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hD,←Real.rpow_sub hD]; congr 1;ring
  rw [←hpow]
  ring

theorem actual_beta_mixture_scalar {d:ℕ} (hd:2≤d) {ρ t:ℝ}
    (hρ0:0≤ρ) (hρ1:ρ<1) (ht:|t|≤1):
    spherePotentialScalar d ρ t =
      (∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v*
        (1-ρ^2*v)^(-(1/2:ℝ))*spherePoissonScalar d (ρ*v) t)/betaSphereMass d := by
  have hD:=D_rho_pos hρ0 hρ1 ht
  have h:=betaKernel_scale d hD
  rw [←betaSub_image hρ0 hρ1,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun v hv=>(hasDerivAt_z_sub (ρ:=ρ) hv.1.ne').hasDerivWithinAt)
      (betaSub_strictAnti hρ0 hρ1).injOn] at h
  have hEq : (∫ v in Ioo (0:ℝ) 1,|( -(1-ρ^2*v^2)/v^2 )| • betaKernel d (D_rho ρ t) (z_sub ρ v)) =
      ∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v*(1-ρ^2*v)^(-(1/2:ℝ))*spherePoissonScalar d (ρ*v) t := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    have hV:0<1-ρ^2*v:=by nlinarith [show ρ^2<1 by nlinarith,show v<1 from hv.2, mul_nonneg (sq_nonneg ρ) hv.1.le]
    have hf:=mixture_integrand_factorization (d:=(d:ℝ)) hρ0 hρ1 hv.1 hv.2 ht
    simp only [betaKernel,betaSphereDensity,spherePoissonScalar,smul_eq_mul]
    rw [Real.rpow_neg hV.le,←Real.sqrt_eq_rpow]
    convert hf using 1 <;> ring
  rw [hEq] at h
  unfold spherePotentialScalar
  exact (eq_div_iff (betaSphereMass_pos hd).ne').mpr h.symm

#print axioms actual_beta_mixture_scalar
end
end R248.Actual
