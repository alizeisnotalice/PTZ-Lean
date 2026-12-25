import R248.ActualBallUpperSlice

/-! Exact physical polar receiver, subtraction of the zero-scale
kernel using the atom's actual integral zero. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open R248.SphereBetaAlgebra
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

theorem ballVectorKernel_polar {d:ℕ} (hd:2≤d) {s r:ℝ} (hr:0<r) (hs:0≤s) (hsr:s<r)
    (u v:UnitSphere d):
    ballVectorKernel (r • u.1-s • v.1)=
      (rieszConstant d/((d:ℝ)-1)/r^d) • sphereDerivativeKernel (s/r) u v:=by
  let ρ:=s/r
  let D:=D_rho ρ ⟪u.1,v.1⟫_ℝ
  have hρ:0≤ρ:=div_nonneg hs hr.le
  have hρ1:ρ<1:=(div_lt_one hr).mpr hsr
  have hP:0<D:=D_rho_pos hρ hρ1 (sphereInner_abs_le u v)
  have hN:‖r • u.1-s • v.1‖=r*Real.sqrt D:=by
    rw [show r • u.1-s • v.1=r • (u.1-ρ • v.1) by
      rw [smul_sub,smul_smul,show r*ρ=s by unfold ρ;field_simp [hr.ne']]]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    congr 1
    rw [show D=‖u.1-ρ • v.1‖^2 from sphere_D_eq_norm ρ u v,Real.sqrt_sq (norm_nonneg _)]
  have hD:D^(-((d:ℝ)+1)/2)=((Real.sqrt D)^(d+1))⁻¹:=by
    rw [show -((d:ℝ)+1)/2= -(((d:ℝ)+1)/2) by ring,Real.rpow_neg hP.le,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hP.le]
    congr 1
    push_cast
    ring
  have hd':((d:ℝ)-1)≠0:=by
    have H:(2:ℝ)≤d:=by exact_mod_cast hd
    linarith
  apply PiLp.ext
  intro i
  unfold ballVectorKernel sphereDerivativeKernel
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  change rieszConstant d/‖r • u.1-s • v.1‖^(d+1)*(r*u.1 i-s*v.1 i)=
     rieszConstant d/((d:ℝ)-1)/r^d*(((d:ℝ)-1)*D^(-((d:ℝ)+1)/2)*(u.1 i-ρ*v.1 i))
  rw [hN,hD,mul_pow,pow_succ r d]
  unfold ρ
  field_simp [hr.ne',hd',(Real.sqrt_pos.2 hP).ne'] <;> ring

theorem ballExterior_ratio {d:ℕ} (hd:0<d) {r s:ℝ} (hr:1+1/(d:ℝ)<r) (hs:s∈Ioc (0:ℝ) 1):
    0<r ∧ 0≤s/r ∧ s/r≤sphereRhoEnd d ∧ s<r:=by
  have hd':0<(d:ℝ):=by positivity
  have hR:0<r:=by linarith [show 0≤1/(d:ℝ) by positivity]
  have hs0:0<s:=hs.1
  have hs1:s≤1:=hs.2
  refine ⟨hR,div_nonneg hs0.le hR.le,?_,?_⟩
  · unfold sphereRhoEnd
    have H:(1+1/(d:ℝ))*(d:ℝ)<r*d:=mul_lt_mul_of_pos_right hr hd'
    rw [show (1+1/(d:ℝ))*(d:ℝ)=(d:ℝ)+1 by field_simp [hd'.ne']] at H
    apply (div_le_div_iff₀ hR (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_right hs1 (by positivity :0≤(d:ℝ)+1)).trans (by linarith)
  · linarith [show 0≤1/(d:ℝ) by positivity]

theorem ballVectorKernel_centered_polar {d:ℕ} (hd:2≤d) {r s:ℝ} (hr:1+1/(d:ℝ)<r) (hs:s∈Ioc (0:ℝ) 1)
    (u v:UnitSphere d):
    ballVectorKernel (r • u.1-s • v.1)-ballVectorKernel (r • u.1)=
     (rieszConstant d/((d:ℝ)-1)/r^d) • (sphereDBoundedMap d (s/r) (u,v)-sphereDBoundedMap d 0 (u,v)):=by
  obtain ⟨hr0,hρ,hρ1,hsr⟩:=ballExterior_ratio (by omega:0<d) hr hs
  rw [sphereDBoundedMap_apply hρ hρ1,sphereDBoundedMap_apply le_rfl (sphereRhoEnd_nonneg d)]
  have H0:=ballVectorKernel_polar hd hr0 (le_rfl:0≤(0:ℝ)) hr0 u v
  simp only [zero_smul,sub_zero,zero_div] at H0
  rw [ballVectorKernel_polar hd hr0 hs.1.le hsr u v,H0,smul_sub]

theorem ballPhysical_polar {d:ℕ} (hd:2≤d) {Q:Space d→Space d} (hQ:Measurable Q) (hI:Integrable Q)
    (hSupp:∀ x,1<‖x‖→Q x=0) (hMean:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0)
    {r:ℝ} (hr:1+1/(d:ℝ)<r) (u:UnitSphere d):
    ballPhysical Q (r • u.1)=(sphereRieszConstant d/r^d)*
      ∫ s in Ioc (0:ℝ) 1,s^(d-1)*ballAngular Q s (s/r) u:=by
  have hd0:0<d:=by omega
  have hDp:0<(d:ℝ):=by positivity
  have hr0:0<r:=by linarith [show 0≤1/(d:ℝ) by positivity]
  have hR:1<r:=by linarith [show 0≤1/(d:ℝ) by positivity]
  let F:=fun y=>⟪Q y,ballVectorKernel (r • u.1-y)-ballVectorKernel (r • u.1)⟫_ℝ
  have h1:Integrable (fun y=>⟪Q y,ballVectorKernel (r • u.1-y)⟫_ℝ):=by
    apply ballPhysical_integrand hQ hI (sub_pos.mpr hR) (r • u.1)
    intro y hy
    have hY:‖y‖≤1:=le_of_not_gt (fun H=>hy (hSupp y H))
    have H:=norm_sub_norm_le (r • u.1) y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr0,sphere_unit_norm,mul_one] at H
    linarith
  have h2:Integrable (fun y=>⟪Q y,ballVectorKernel (r • u.1)⟫_ℝ):=
    (hI.norm.mul_const _).mono' (hQ.inner measurable_const).aestronglyMeasurable (Eventually.of_forall fun y=>by
      rw [Real.norm_eq_abs];exact abs_real_inner_le_norm _ _)
  have hF:Integrable F:=(h1.sub h2).congr (Eventually.of_forall fun y=>by unfold F;rw [inner_sub_right];rfl)
  have hZ:ballPhysical Q (r • u.1)=∫ y,F y:=by
    unfold ballPhysical F
    simp_rw [inner_sub_right]
    rw [integral_sub h1 h2,hMean _,sub_zero]
  rw [hZ,sphere_polar_integral_radial_first hd0 hF]
  let G:=fun s:ℝ=>s^(d-1)*(∫ v:UnitSphere d,F (s • v.1) ∂sphereSurface d)
  change (∫ s in Ioi 0,G s)=_
  have hCut:∀ s:ℝ, s∈Ioi 0→ G s=(Ioc (0:ℝ) 1).indicator G s:=by
    intro s hs
    by_cases h:s∈Ioc (0:ℝ) 1
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      have hS:1<s:=by by_contra! HH;exact h ⟨hs,HH⟩
      have hZ':∀ v:UnitSphere d,F (s • v.1)=0:=by
        intro v
        have HH:‖s • v.1‖=s:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,sphere_unit_norm,mul_one]
        unfold F
        rw [hSupp _ (HH.symm ▸ hS)];simp
      unfold G
      simp [hZ']
  rw [setIntegral_congr_fun measurableSet_Ioi hCut,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioi_self)]
  have hG:∀ s∈Ioc (0:ℝ) 1,G s=(sphereRieszConstant d/r^d)*(s^(d-1)*ballAngular Q s (s/r) u):=by
    intro s hs
    unfold G F ballAngular
    rw [sphereSurface_integral_eq hd0]
    simp_rw [ballVectorKernel_centered_polar hd hr hs u,real_inner_smul_right,integral_const_mul]
    unfold sphereRieszConstant
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hG,integral_const_mul]

theorem ballPhysical_polar_positive_bound {d:ℕ} (hd:2≤d) {Q:Space d→Space d} (hQ:Measurable Q) (hI:Integrable Q)
    (hSupp:∀ x,1<‖x‖→Q x=0) (hMean:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0)
    {r:ℝ} (hr:1+1/(d:ℝ)<r) (u:UnitSphere d):
    ENNReal.ofReal (r^(d-1))*ENNReal.ofReal |ballPhysical Q (r • u.1)|≤
      ENNReal.ofReal (sphereRieszConstant d)*ENNReal.ofReal (1/r)*
        (∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*ENNReal.ofReal |ballAngular Q s (s/r) u|):=by
  have hr0:0<r:=by linarith [show 0≤1/(d:ℝ) by positivity]
  have hC:0<sphereRieszConstant d:=by
    unfold sphereRieszConstant
    have H:(2:ℝ)≤d:=by exact_mod_cast hd
    exact div_pos (mul_pos (sphereArea_pos (by omega)) (rieszConstant_pos _)) (by linarith)
  rw [ballPhysical_polar hd hQ hI hSupp hMean hr,abs_mul,abs_of_pos (div_pos hC (pow_pos hr0 _)),ENNReal.ofReal_mul (div_nonneg hC.le (by positivity)),←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
  have he:r^(d-1)*(sphereRieszConstant d/r^d)=sphereRieszConstant d*(1/r):=by
    rw [show r^d=r^(d-1)*r from by
      have hd':d=(d-1)+1:=by omega
      conv_lhs => rw [hd',pow_succ]]
    field_simp [hr0.ne'] <;> ring
  rw [he,ENNReal.ofReal_mul hC.le]
  apply mul_le_mul_left'
  have H:=enorm_integral_le_lintegral_enorm (μ:=volume.restrict (Ioc (0:ℝ) 1)) (fun s=>s^(d-1)*ballAngular Q s (s/r) u)
  simp_rw [←ofReal_norm_eq_enorm,Real.norm_eq_abs] at H
  refine H.trans_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [abs_mul,abs_of_nonneg (pow_nonneg hs.1.le _),ENNReal.ofReal_mul (pow_nonneg hs.1.le _)]

end
end R248.Actual
