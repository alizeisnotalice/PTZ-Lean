import R248.ActualShellInput
import R248.ActualCubeAffine
import R248.ActualSpherePolarRadial
import R248.ActualSphereBetaAlgebra

/-! Direct shell integration of the genuine classical kernel. The angular
receiver in the source is separated from its physical radial integration.
No Fourier multiplier is replaced by the polar model. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Metric Complex
open R248.SphereBetaAlgebra
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def realRieszKernel {d:ℕ} (i:Fin d) (x:Space d):ℝ:=rieszConstant d*x i/‖x‖^(d+1)

theorem classicalKernel_eq_realRiesz {d:ℕ} (i:Fin d) (x:Space d):
    classicalKernel i x=(realRieszKernel i x:ℂ):=rfl

theorem realRieszKernel_measurable {d:ℕ} (i:Fin d):Measurable (realRieszKernel i):=by
  unfold realRieszKernel
  exact (measurable_const.mul (EuclideanSpace.proj i).continuous.measurable).div (continuous_norm.measurable.pow_const _)

theorem realRieszKernel_far {d:ℕ} (i:Fin d) (x:Space d) {δ:ℝ} (hδ:0<δ) (hx:δ≤‖x‖):
    |realRieszKernel i x|≤rieszConstant d/δ^d:=by
  rw [←Real.norm_eq_abs,←Complex.norm_real,←classicalKernel_eq_realRiesz]
  exact classicalKernel_far_norm i x hδ hx

def shellRealBand {n:ℕ} (wfreq r₀:ℝ) (x:Space (n+1)):ℝ:=
  (shellInterval wfreq).indicator (fun _=>Real.cos (wfreq*Real.sqrt (n+1:ℕ)*x 0/‖x‖)) (‖x‖/r₀)

theorem shellTest_eq_band {n:ℕ} (b:GeometricBasis) (r₀:ℝ) (K:ℕ) (x:Space (n+1)):
    shellTest b r₀ K x=((∑ k∈range K,shellRealBand (shellFrequency b k) r₀ x):ℝ):=by
  unfold shellTest
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold shellRealBand
  by_cases h:‖x‖/r₀∈shellInterval (shellFrequency b k) <;> simp [h]

theorem shellRealBand_measurable {n:ℕ} (wfreq r₀:ℝ):Measurable (shellRealBand (n:=n) wfreq r₀):=by
  unfold shellRealBand
  have hP:Measurable (fun x:Space (n+1)=>Real.cos (wfreq*Real.sqrt (n+1:ℕ)*x 0/‖x‖)):=
    Real.continuous_cos.measurable.comp ((measurable_const.mul (EuclideanSpace.proj (0:Fin (n+1))).continuous.measurable).div continuous_norm.measurable)
  have hR:Measurable (fun x:Space (n+1)=>‖x‖/r₀):=continuous_norm.measurable.div_const _
  have hS:MeasurableSet ((fun x:Space (n+1)=>‖x‖/r₀)⁻¹' shellInterval wfreq):=hR (show MeasurableSet (shellInterval _) from measurableSet_Icc)
  exact hP.indicator hS

theorem shellRealBand_bound {n:ℕ} (wfreq r₀:ℝ) (x:Space (n+1)):|shellRealBand wfreq r₀ x|≤1:=by
  unfold shellRealBand
  by_cases h:‖x‖/r₀∈shellInterval wfreq
  · rw [indicator_of_mem h];exact Real.abs_cos_le_one _
  · rw [indicator_of_notMem h];norm_num

theorem shellRealBand_integrable {n:ℕ} {wfreq r₀:ℝ} (hwfreq:1≤wfreq) (hr:0<r₀):
    Integrable (shellRealBand (n:=n) wfreq r₀):=by
  let S:=cutoffRegion (d:=n+1) (2*r₀)
  have hM:=shellRealBand_measurable (n:=n) wfreq r₀
  have hB:=shellRealBand_bound (n:=n) wfreq r₀
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space (n+1))):=⟨by rw [Measure.restrict_apply_univ];exact cutoffRegion_finite _⟩
  have H:Integrable (shellRealBand (n:=n) wfreq r₀) (volume.restrict S):=
    (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hB x)
  apply ((integrable_indicator_iff (cutoffRegion_measurable _)).mpr H).congr
  exact Eventually.of_forall fun x=>by
    by_cases hx:x∈S
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      unfold shellRealBand
      symm
      apply indicator_of_notMem
      intro h
      have hU: (2/1000:ℝ)/wfreq^2≤2/1000:=div_le_self (by norm_num) (one_le_pow₀ hwfreq)
      have hX:2<‖x‖/r₀:=(lt_div_iff₀ hr).mpr (lt_of_not_ge hx)
      linarith [h.2]

theorem shellRealBand_nonzero_radius {n:ℕ} {wfreq r₀:ℝ} (hr:0<r₀) {x:Space (n+1)}
    (hx:shellRealBand wfreq r₀ x≠0):
    1+(1/1000:ℝ)/wfreq^2≤‖x‖/r₀:=by
  have h:‖x‖/r₀∈shellInterval wfreq:=Classical.byContradiction (fun hh=>hx (indicator_of_notMem hh _))
  exact h.1

theorem shellBand_kernel_integrable {n:ℕ} {wfreq r₀ s:ℝ} (hwfreq:1≤wfreq) (hr:0<r₀)
    (hs:0≤s) (hsep:s<1+(1/1000:ℝ)/wfreq^2) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    Integrable (fun y=>realRieszKernel i ((r₀*s) • v.1-y)*shellRealBand wfreq r₀ y):=by
  have hI:=shellRealBand_integrable (n:=n) hwfreq hr
  let δ:=r₀*(1+(1/1000:ℝ)/wfreq^2-s)
  have hδ:0<δ:=mul_pos hr (sub_pos.mpr hsep)
  have hM:Measurable (fun y=>realRieszKernel i ((r₀*s) • v.1-y)*shellRealBand wfreq r₀ y):=
    ((realRieszKernel_measurable i).comp (measurable_const.sub measurable_id)).mul (shellRealBand_measurable _ _)
  apply (hI.abs.const_mul (rieszConstant (n+1)/δ^(n+1))).mono' hM.aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    by_cases hy:shellRealBand wfreq r₀ y=0
    · dsimp only;rw [hy,mul_zero,norm_zero,abs_zero,mul_zero]
    · have hY:=shellRealBand_nonzero_radius hr hy
      have H:=norm_sub_norm_le y ((r₀*s) • v.1)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le hs),sphere_unit_norm,mul_one,norm_sub_rev] at H
      have hsY:δ≤‖(r₀*s) • v.1-y‖:=by unfold δ;have HH:=(le_div_iff₀ hr).mp hY;linarith
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (realRieszKernel_far i _ hδ hsY) (abs_nonneg _)

theorem realRieszKernel_polar {d:ℕ} (hd:0<d) (i:Fin d) {s r:ℝ} (hs:0≤s) (hr:0<r) (hsr:s<r)
    (v u:UnitSphere d):
    r^(d-1)*realRieszKernel i (s • v.1-r • u.1)=
      (rieszConstant d/r)*((s/r)*v.1 i-u.1 i)*(D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2)):=by
  let ρ:=s/r
  let D:=D_rho ρ ⟪u.1,v.1⟫_ℝ
  have hNorm:‖ρ • v.1-u.1‖^2=D:=by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs hr.le),sphere_unit_norm,sphere_unit_norm,inner_smul_left]
    unfold D D_rho
    rw [real_inner_comm v.1 u.1]
    simp only [starRingEnd_apply,star_trivial]
    unfold ρ
    ring
  have hP:0<D:=by
    rw [←hNorm]
    apply sq_pos_of_pos
    have H:=norm_sub_norm_le u.1 (ρ • v.1)
    rw [sphere_unit_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs hr.le),sphere_unit_norm,mul_one,norm_sub_rev] at H
    have hρ:ρ<1:=(div_lt_one hr).mpr hsr
    linarith
  have hN:‖s • v.1-r • u.1‖=r*Real.sqrt D:=by
    have H:s • v.1-r • u.1=r • (ρ • v.1-u.1):=by
      rw [smul_sub,smul_smul,show r*ρ=s by unfold ρ;field_simp [hr.ne']]
    rw [H,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    congr 1
    rw [←hNorm,Real.sqrt_sq (norm_nonneg _)]
  have hD:D^(-(((d:ℝ)+1)/2))=((Real.sqrt D)^(d+1))⁻¹:=by
    rw [Real.rpow_neg hP.le,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hP.le]
    congr 1
    push_cast
    ring
  change _=(rieszConstant d/r)*(ρ*v.1 i-u.1 i)*D^(-(((d:ℝ)+1)/2))
  rw [hD]
  unfold realRieszKernel
  rw [PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,hN,mul_pow]
  have hdP:d+1=(d-1)+2:=by omega
  rw [hdP,pow_add r,pow_add (Real.sqrt D)]
  unfold ρ
  field_simp [hr.ne',(Real.sqrt_pos.2 hP).ne']
  ring

theorem normalized_shell_band_polar {n:ℕ} {wfreq s:ℝ} (hwfreq:1≤wfreq) (hs:0≤s)
    (hsep:s<1+(1/1000:ℝ)/wfreq^2) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    ∫ y,realRieszKernel i (s • v.1-y)*shellRealBand wfreq 1 y=
      (rieszConstant (n+1)*sphereArea (n+1))*∫ r in shellInterval wfreq,
        (1/r)*∫ u:UnitSphere (n+1),((s/r)*v.1 i-u.1 i)*
          (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-((((n+1:ℕ):ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt (n+1:ℕ)*u.1 0) ∂sphereProb (n+1):=by
  let d:=n+1
  let F:=fun y:Space d=>realRieszKernel i (s • v.1-y)*shellRealBand wfreq 1 y
  have hI:Integrable F:=by simpa only [one_mul] using shellBand_kernel_integrable hwfreq (r₀:=1) zero_lt_one hs hsep v i
  rw [sphere_polar_integral_radial_first (by omega : 0<d) hI]
  let G:=fun r:ℝ=>(1/r)*∫ u:UnitSphere d,((s/r)*v.1 i-u.1 i)*
          (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt d*u.1 0) ∂sphereProb d
  change (∫ r in Ioi (0:ℝ),r^(d-1)*∫ u:UnitSphere d,F (r • u.1) ∂sphereSurface d)=
     (rieszConstant d*sphereArea d)*∫ r in shellInterval wfreq,G r
  have hIncl:shellInterval wfreq⊆Ioi (0:ℝ):=by
    intro r hr
    change 0<r
    have H:1+(1/1000:ℝ)/wfreq^2≤r:=hr.1
    linarith [div_nonneg (by norm_num : (0:ℝ)≤1/1000) (sq_nonneg wfreq)]
  have hSm:MeasurableSet (shellInterval wfreq):=measurableSet_Icc
  have hInt:∀ r:ℝ,0<r → r^(d-1)*∫ u:UnitSphere d,F (r • u.1) ∂sphereSurface d=
      (shellInterval wfreq).indicator (fun r=>(rieszConstant d*sphereArea d)*G r) r:=by
    intro r hr
    have hNorm:∀ u:UnitSphere d,‖r • u.1‖=r:=by intro u;rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,sphere_unit_norm,mul_one]
    by_cases h:r∈shellInterval wfreq
    · rw [indicator_of_mem h,sphereSurface_integral_eq (by omega : 0<d)]
      have hsr:s<r:=hsep.trans_le h.1
      have hF:∀ u:UnitSphere d,F (r • u.1)=realRieszKernel i (s • v.1-r • u.1)*Real.cos (wfreq*Real.sqrt d*u.1 0):=by
        intro u
        unfold F shellRealBand
        rw [hNorm,div_one,indicator_of_mem h,PiLp.smul_apply,smul_eq_mul]
        congr 2
        field_simp [hr.ne']
        simp only [d,Nat.cast_succ,add_comm]
        ring
      simp_rw [hF]
      rw [←mul_assoc,mul_comm (r^(d-1)) (sphereArea d),mul_assoc,←integral_const_mul]
      have hK:∀ u:UnitSphere d,r^(d-1)*(realRieszKernel i (s • v.1-r • u.1)*Real.cos (wfreq*Real.sqrt d*u.1 0))=
          (rieszConstant d/r)*(((s/r)*v.1 i-u.1 i)*(D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt d*u.1 0)):=by
        intro u
        rw [←mul_assoc,realRieszKernel_polar (by omega) i hs hr hsr v u]
        ring
      simp_rw [hK,integral_const_mul]
      unfold G
      ring
    · rw [indicator_of_notMem h]
      have hf:∀ u:UnitSphere d,F (r • u.1)=0:=by
        intro u
        unfold F shellRealBand
        rw [hNorm,div_one,indicator_of_notMem h,mul_zero]
      simp [hf]
  have hA:(∫ r in Ioi (0:ℝ),r^(d-1)*∫ u:UnitSphere d,F (r • u.1) ∂sphereSurface d)=
      ∫ r in Ioi (0:ℝ),(shellInterval wfreq).indicator (fun r=>(rieszConstant d*sphereArea d)*G r) r:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hInt r hr
  rw [hA,integral_indicator hSm,Measure.restrict_restrict hSm,inter_eq_left.mpr hIncl,integral_const_mul]


theorem shellRealBand_scale {n:ℕ} (wfreq:ℝ) {r₀:ℝ} (hr:0<r₀) (x:Space (n+1)):
    shellRealBand wfreq r₀ (r₀ • x)=shellRealBand wfreq 1 x:=by
  unfold shellRealBand
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_div_cancel_left₀ _ hr.ne',div_one,PiLp.smul_apply,smul_eq_mul]
  by_cases h:x=0
  · subst x;simp
  · congr 1
    funext t
    congr 1
    field_simp [hr.ne',show ‖x‖≠0 from norm_ne_zero_iff.mpr h]
    ring

theorem shellRealKernel_scale {d:ℕ} (i:Fin d) {r₀:ℝ} (hr:0<r₀) (x:Space d):
    realRieszKernel i (r₀ • x)=(r₀^d)⁻¹*realRieszKernel i x:=by
  have H:=classicalKernel_smul i hr x
  rw [classicalKernel_eq_realRiesz,classicalKernel_eq_realRiesz,Complex.real_smul,←Complex.ofReal_mul,Complex.ofReal_inj] at H
  exact H

theorem shellRealBand_integral_scale {n:ℕ} (wfreq s:ℝ) {r₀:ℝ} (hr:0<r₀)
    (v:UnitSphere (n+1)) (i:Fin (n+1)):
    ∫ y,realRieszKernel i ((r₀*s) • v.1-y)*shellRealBand wfreq r₀ y=
      ∫ y,realRieszKernel i (s • v.1-y)*shellRealBand wfreq 1 y:=by
  let d:=n+1
  let F:=fun y:Space d=>realRieszKernel i ((r₀*s) • v.1-y)*shellRealBand wfreq r₀ y
  let G:=fun y:Space d=>realRieszKernel i (s • v.1-y)*shellRealBand wfreq 1 y
  have H:=affine_integral F (0:Space d) hr
  simp only [zero_add,smul_eq_mul] at H
  have hEq:∀ y:Space d,F (r₀ • y)=(r₀^d)⁻¹*G y:=by
    intro y
    unfold F G
    rw [←smul_smul,←smul_sub,shellRealKernel_scale i hr,shellRealBand_scale wfreq hr]
    ring
  simp_rw [hEq,integral_const_mul] at H
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hr.ne')) H).symm

def normalizedShellAngular {n:ℕ} (wfreq s:ℝ) (v:UnitSphere (n+1)) (i:Fin (n+1)) (r:ℝ):ℝ:=
  (1/r)*∫ u:UnitSphere (n+1),((s/r)*v.1 i-u.1 i)*
       (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-((((n+1:ℕ):ℝ)+1)/2))*
       Real.cos (wfreq*Real.sqrt (n+1:ℕ)*u.1 0) ∂sphereProb (n+1)

theorem actual_shell_convolution_polar {n:ℕ} (b:GeometricBasis) (K:ℕ) {r₀ s L:ℝ}
    (hr:0<r₀) (hs:0≤s) (hL:0<L) (hfreq:∀ k∈range K,shellFrequency b k≤L)
    (hsep:s<1+(1/1000:ℝ)/L^2) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    convolution (classicalKernel i) (shellTest b r₀ K) ((r₀*s) • v.1)=
      ((rieszConstant (n+1)*sphereArea (n+1))*∑ k∈range K,
        ∫ r in shellInterval (shellFrequency b k),normalizedShellAngular (shellFrequency b k) s v i r:ℝ):=by
  let d:=n+1
  let x:Space d:=(r₀*s) • v.1
  have hsepK:∀ k∈range K,s<1+(1/1000:ℝ)/(shellFrequency b k)^2:=by
    intro k hk
    have H: (1/1000:ℝ)/L^2≤(1/1000:ℝ)/(shellFrequency b k)^2:=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos (shellFrequency_pos b k) 2) (pow_le_pow_left₀ (shellFrequency_pos b k).le (hfreq k hk) 2)
    linarith
  have hI:∀ k∈range K,Integrable (fun y:Space d=>realRieszKernel i (x-y)*shellRealBand (shellFrequency b k) r₀ y):=
    fun k hk=>shellBand_kernel_integrable (shellFrequency_ge_one b k) hr hs (hsepK k hk) v i
  rw [convolution_commute_source]
  have hE:∀ y:Space d,classicalKernel i (x-y)*shellTest b r₀ K y=
      ((∑ k∈range K,realRieszKernel i (x-y)*shellRealBand (shellFrequency b k) r₀ y):ℝ):=by
    intro y
    rw [classicalKernel_eq_realRiesz,shellTest_eq_band,←Complex.ofReal_mul,Finset.mul_sum]
  change (∫ y,classicalKernel i (x-y)*shellTest b r₀ K y)=_
  simp_rw [hE]
  rw [integral_complex_ofReal,integral_finset_sum _ hI]
  have hP:∀ k∈range K,
      (∫ y,realRieszKernel i (x-y)*shellRealBand (shellFrequency b k) r₀ y)=
        (rieszConstant d*sphereArea d)*∫ r in shellInterval (shellFrequency b k),normalizedShellAngular (shellFrequency b k) s v i r:=by
    intro k hk
    unfold x
    rw [shellRealBand_integral_scale _ _ hr]
    exact normalized_shell_band_polar (shellFrequency_ge_one b k) hs (hsepK k hk) v i
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl hP

end
end R248.Actual
