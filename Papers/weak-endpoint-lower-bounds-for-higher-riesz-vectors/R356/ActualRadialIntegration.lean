import R356.ActualHarmonicMean
import R248.ActualSpherePolarRadial
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- Genuine radial integrability, with the Euclidean polar Jacobian. -/
theorem radial_integrable {d:ℕ} (hd:0<d) {g:ℝ→ℝ} (hg:Measurable g)
    (hi:IntegrableOn (fun r=>r^(d-1)*g r) (Ioi (0:ℝ))):
    Integrable (fun x:Space d=>g ‖x‖):=by
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  letI:Nontrivial (Space d):=inferInstance
  let μ:Measure (Space d):=volume
  let ν:=Measure.volumeIoiPow (d-1)
  let G:Set.Ioi (0:ℝ)→ℝ:=fun r=>g r.1
  have hG:Integrable G ν:=by
    unfold ν Measure.volumeIoiPow
    apply (integrable_withDensity_iff_integrable_smul' (E:=ℝ)
      (f:=fun r:Set.Ioi (0:ℝ)=>ENNReal.ofReal (r.1^(d-1))) (by fun_prop)
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mpr
    have hcomp:Integrable (fun r:Set.Ioi (0:ℝ)=>r.1^(d-1)*g r.1) (volume.comap Subtype.val):=
      (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hi
    apply hcomp.congr
    exact Eventually.of_forall (fun r=>by simp [G,ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _)])
  have hprod:Integrable (fun z:UnitSphere d×Set.Ioi (0:ℝ)=>G z.2) (μ.toSphere.prod ν):=by
    apply (integrable_prod_iff' ((hg.comp (measurable_subtype_coe.comp measurable_snd)).aestronglyMeasurable)).mpr
    constructor
    · exact Eventually.of_forall (fun r=>by change Integrable (fun _:UnitSphere d=>G r) μ.toSphere;exact integrable_const _)
    · change Integrable (fun r=>∫ _ : UnitSphere d,‖G r‖ ∂μ.toSphere) ν
      simp_rw [integral_const,smul_eq_mul]
      exact hG.norm.const_mul _
  have hPres:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hPres
  have hcomp:Integrable (fun x:({(0:Space d)}ᶜ:Set (Space d))=>g ‖x.1‖) (μ.comap Subtype.val):=
    (hPres.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mpr hprod
  have hrest:IntegrableOn (fun x:Space d=>g ‖x‖) ({0}ᶜ:Set (Space d)) μ:=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mpr hcomp
  simpa [IntegrableOn,μ,restrict_compl_singleton] using hrest

lemma gaussian_radial_integrable {d:ℕ} (hd:0<d) (m:ℕ) {t:ℝ} (ht:0<t):
    Integrable (fun x:Space d=>‖x‖^m*Real.exp (-t*‖x‖^2)):=by
  apply radial_integrable hd (g:=fun r=>r^m*Real.exp (-t*r^2)) (by fun_prop)
  have hi:=integrableOn_rpow_mul_exp_neg_mul_sq ht (s:=(d-1:ℕ)+(m:ℝ)) (by linarith [show (0:ℝ)≤((d-1:ℕ):ℝ)+(m:ℝ) by positivity])
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change r^((d-1:ℕ)+(m:ℝ))*Real.exp (-t*r^2)=r^(d-1)*(r^m*Real.exp (-t*r^2))
  rw [Real.rpow_add hr,Real.rpow_natCast,Real.rpow_natCast]
  ring

/-- A true homogeneous polynomial has a finite angular maximum, and its
homogeneity controls growth over all of Euclidean space. -/
lemma hom_global_bound {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f):
    ∃ C>0,∀ x,|f x|≤C*‖x‖^k:=by
  letI:CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C,hC⟩:=(isCompact_univ : IsCompact (univ:Set (UnitSphere d))).exists_bound_of_continuousOn
    (hf.smooth.continuous.comp continuous_subtype_val).continuousOn
  refine ⟨max C 1,by positivity,?_⟩
  intro x
  by_cases hx:x=0
  · subst x
    by_cases hk:k=0
    · subst k
      let u:UnitSphere d:=⟨sphereAxis ⟨0,hd⟩,mem_sphere_zero_iff_norm.mpr (sphereAxis_norm _)⟩
      have he:=sphereHom_degree_zero_const hf u.1
      rw [←he,pow_zero,mul_one]
      exact (hC u (mem_univ _)).trans (le_max_left _ _)
    · have H:=hf.scale 2 (by norm_num) 0
      rw [smul_zero] at H
      have hp:1<(2:ℝ)^k:=one_lt_pow₀ (by norm_num) hk
      have hz:f 0=0:=by nlinarith
      simp [hz,zero_pow hk]
  · let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    have he:‖x‖ • u.1=x:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    have hF:f x=‖x‖^k*f u.1:=by rw [←hf.scale _ (norm_pos_iff.mpr hx),he]
    rw [hF,abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC u (mem_univ _)).trans (le_max_left _ _)) (pow_nonneg (norm_nonneg _) _)

lemma shifted_gaussian_integrable {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f)
    (a:Space d) {t:ℝ} (ht:0<t):
    Integrable (fun x:Space d=>Real.exp (-t*‖x‖^2)*f (a+x)):=by
  obtain ⟨C,hC,hB⟩:=hom_global_bound hd hf
  let A:=C*(2*(1+‖a‖))^k
  have hI:Integrable (fun x:Space d=>A*(Real.exp (-t*‖x‖^2)+‖x‖^k*Real.exp (-t*‖x‖^2))):=by
    have h0:=gaussian_radial_integrable hd 0 ht
    simp only [pow_zero,one_mul] at h0
    exact (h0.add (gaussian_radial_integrable hd k ht)).const_mul _
  apply hI.mono' (((by fun_prop : Continuous (fun x:Space d=>Real.exp (-t*‖x‖^2))).mul (hf.smooth.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hC':0≤C:=hC.le
  have hA:0≤A:=by unfold A;positivity
  have hs:‖a+x‖≤2*(1+‖a‖)*max 1 ‖x‖:=by
    have h1:=le_max_left 1 ‖x‖
    have h2:=le_max_right 1 ‖x‖
    have h3:=norm_add_le a x
    calc
      _≤‖a‖+‖x‖:=h3
      _≤‖a‖*max 1 ‖x‖+max 1 ‖x‖:=add_le_add (by simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg a)) h2
      _≤_:=by nlinarith [mul_nonneg (norm_nonneg a) (show 0 ≤ max 1 ‖x‖ by positivity)]
  have hpow:‖a+x‖^k≤(2*(1+‖a‖))^k*(1+‖x‖^k):=by
    apply (pow_le_pow_left₀ (norm_nonneg _) hs _).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h:1≤‖x‖
    · rw [max_eq_right h];linarith
    · rw [max_eq_left (le_of_not_ge h),one_pow];linarith [pow_nonneg (norm_nonneg x) k]
  have hb:|f (a+x)|≤A*(1+‖x‖^k):=
    (hB _).trans (by unfold A;rw [mul_assoc];exact mul_le_mul_of_nonneg_left hpow hC')
  calc
    _≤Real.exp (-t*‖x‖^2)*(A*(1+‖x‖^k)):=mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _=_:=by ring

/-- Exact real harmonic Gaussian mean about every real center. -/
theorem harmonic_gaussian_mean {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (a:Space d) {t:ℝ} (ht:0<t):
    (∫ x:Space d,Real.exp (-t*‖x‖^2)*f (a+x))=
      f a*(Real.pi/t)^((d:ℝ)/2):=by
  rw [sphere_polar_integral_radial_first hd (shifted_gaussian_integrable hd hf.1 a ht)]
  have hAng (r:ℝ) (hr:0<r):(∫ u:UnitSphere d,Real.exp (-t*‖r • u.1‖^2)*f (a+r • u.1) ∂sphereSurface d)=
      Real.exp (-t*r^2)*sphereArea d*f a:=by
    simp_rw [norm_smul,sphere_unit_norm,mul_one,Real.norm_eq_abs,sq_abs,integral_const_mul]
    rw [sphereSurface_integral_eq hd]
    change Real.exp (-t*r^2)*(sphereArea d*sphereMean f a r)=_
    rw [harmonic_mean_value hd hf a hr.le]
    ring
  have hG:=gaussian_radial_integrable hd 0 ht
  simp only [pow_zero,one_mul] at hG
  have hGauss:=sphere_polar_integral_radial_first hd hG
  have hGauss' : (∫ x:Space d,Real.exp (-t*‖x‖^2))=
      ∫ r in Ioi (0:ℝ),r^(d-1)*(Real.exp (-t*r^2)*sphereArea d):=by
    rw [hGauss]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp [norm_smul,sphere_unit_norm,Real.norm_eq_abs,sq_abs,sphereArea,Measure.real,mul_comm]
  have h1:(∫ r in Ioi (0:ℝ),r^(d-1)*∫ u:UnitSphere d,Real.exp (-t*‖r • u.1‖^2)*f (a+r • u.1) ∂sphereSurface d)=
      ∫ r in Ioi (0:ℝ),f a*(r^(d-1)*(Real.exp (-t*r^2)*sphereArea d)):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change r^(d-1)*(∫ u:UnitSphere d,Real.exp (-t*‖r • u.1‖^2)*f (a+r • u.1) ∂sphereSurface d)=_
    rw [hAng r hr]
    ring
  rw [h1,integral_const_mul,←hGauss',GaussianFourier.integral_rexp_neg_mul_sq_norm ht,finrank_euclideanSpace_fin]

#print axioms harmonic_gaussian_mean
end
end R356.Actual
