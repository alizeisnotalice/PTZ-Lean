import R248.ActualShellCoefficient
import R248.ActualShellCount

/-! The actual shell angular expansion, with all physical and
sphere-derivative bridges already proved. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Finset
open R248.SphereBetaAlgebra
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

theorem angularShellResponse_contOn {n:ℕ} (hd:256≤n+1) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt ((n+1:ℕ):ℝ)≤1/(4000*ω^2)) (hD:1/((n+1:ℕ):ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow (n+1)) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    ContinuousOn (fun r=>(1/r)*angularShellResponse ω (s/r) v i i) (shellInterval ω):=by
  let d:=n+1
  let lo:=1+(1/1000:ℝ)/ω^2
  let hi:=1+(2/1000:ℝ)/ω^2
  let R:=fun x:ℝ=>max lo (min x hi)
  have hR:Continuous R:=continuous_const.max (continuous_id.min continuous_const)
  have hW:lo≤hi:=by
    unfold lo hi
    have H:0≤(1/1000:ℝ)/ω^2:=by positivity
    have HE:(2/1000:ℝ)/ω^2=2*((1/1000:ℝ)/ω^2):=by ring
    rw [HE]
    linarith
  have hRI:∀ x,R x∈shellInterval ω:=by
    intro x
    exact ⟨le_max_left _ _,max_le hW (min_le_right _ _)⟩
  have hPos:∀ x,0<R x:=fun x=>zero_lt_one.trans_le (shellInterval_radial_bounds hω (hRI x)).1
  let ρ:=fun x=>s/R x
  have hρC:Continuous ρ:=continuous_const.div hR (fun x=>(hPos x).ne')
  have hρ (x:ℝ):0<ρ x ∧ ρ x<1:=by
    have H:=shellParameter_bounds hd hω hMargin hD hs (hRI x)
    exact ⟨H.1,H.2.1⟩
  let T:=fun p:ℝ×UnitSphere d=>D_rho (ρ p.1) ⟪p.2.1,v.1⟫_ℝ
  have hTC:Continuous T:=by unfold T D_rho;fun_prop
  have hTP:∀ p,0<T p:=fun p=>D_rho_pos (hρ p.1).1.le (hρ p.1).2 (sphereInner_abs_le p.2 v)
  let G:=fun p:ℝ×UnitSphere d=>Real.cos (ω*Real.sqrt (d:ℝ)*p.2.1 i)*
    ⟪sphereAxis i,sphereDerivativeKernel (ρ p.1) p.2 v⟫_ℝ
  have hG:Continuous G:=by
    unfold G sphereDerivativeKernel
    have hA:Continuous (fun p:ℝ×UnitSphere d=>((d:ℝ)-1)*(T p)^(-((d:ℝ)+1)/2)):=
      continuous_const.mul (hTC.rpow_const (fun p=>Or.inl (hTP p).ne'))
    have hB:Continuous (fun p:ℝ×UnitSphere d=>p.2.1-ρ p.1 • v.1):=
      (continuous_subtype_val.comp continuous_snd).sub ((hρC.comp continuous_fst).smul continuous_const)
    exact (Real.continuous_cos.comp (continuous_const.mul ((sphere_coord_cont i).comp continuous_snd))).mul
      (continuous_const.inner (hA.smul hB))
  have hInt:Continuous (fun r:ℝ=>∫ u:UnitSphere d,G (r,u) ∂sphereProb d):=by
    have H:=sphereParamIntegral_cont hG
    unfold sphereProb
    simp_rw [integral_smul_measure,smul_eq_mul]
    exact continuous_const.mul H
  have hC:Continuous (fun r=> (1/R r)*∫ u:UnitSphere d,G (r,u) ∂sphereProb d):=
    (continuous_const.div hR (fun x=>(hPos x).ne')).mul hInt
  apply hC.continuousOn.congr
  intro r hr
  have hmin:min r hi=r:=min_eq_left hr.2
  have hmax:max lo r=r:=max_eq_right hr.1
  have hEq:R r=r:=by unfold R;rw [hmin,hmax]
  unfold G ρ
  dsimp only
  rw [hEq]
  rfl

theorem angularShellResponse_integrableOn {n:ℕ} (hd:256≤n+1) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt ((n+1:ℕ):ℝ)≤1/(4000*ω^2)) (hD:1/((n+1:ℕ):ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow (n+1)) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    IntegrableOn (fun r=>(1/r)*angularShellResponse ω (s/r) v i i) (shellInterval ω):=
  (angularShellResponse_contOn hd hω hMargin hD hs v i).integrableOn_compact isCompact_Icc

theorem one_shell_expansion_error {n:ℕ} (hd:256≤n+1) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt ((n+1:ℕ):ℝ)≤1/(4000*ω^2)) (hD:1/((n+1:ℕ):ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow (n+1)) (v:UnitSphere (n+1)) {i j:Fin (n+1)} (hij:i≠j)
    (hv:|Real.sqrt ((n+1:ℕ):ℝ)*v.1 i|≤4):
    |(-sphereRieszConstant (n+1))*(∫ r in shellInterval ω,(1/r)*angularShellResponse ω (s/r) v i i)
      -(1-(v.1 i)^2)*shellCoeff ω s i j*Real.sin (ω*(Real.sqrt ((n+1:ℕ):ℝ)*v.1 i))|≤
      100/Real.sqrt ((n+1:ℕ):ℝ)+1/ω+10*ω/Real.sqrt ((n+1:ℕ):ℝ):=by
  let d:=n+1
  let R:=Real.sqrt (d:ℝ)
  let C:=sphereRieszConstant d
  let z:=R*v.1 i
  let P:=1-(v.1 i)^2
  let F:=fun r=> -C*((1/r)*angularShellResponse ω (s/r) v i i)
  let G:=fun r=>C*R*ω/s*P*Real.sin (ω*z)*sphereAngularB ω (s/r) i j
  have hdR:(256:ℝ)≤d:=by unfold d;exact_mod_cast hd
  have hR:0<R:=by unfold R;positivity
  have hR2:R^2=(d:ℝ):=Real.sq_sqrt (by linarith)
  have hRL:16≤R:=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hω0:0<ω:=by linarith
  obtain ⟨hs0,hs1⟩:=shellWindow_radius_bounds hd hs
  have hsp:0<s:=by linarith
  have hV:|v.1 i|≤4/R:=by
    apply (le_div_iff₀ hR).mpr
    change |R*v.1 i|≤4 at hv
    rw [abs_mul,abs_of_pos hR] at hv
    linarith
  have hVi:|v.1 i|<1:=hV.trans_lt ((div_lt_iff₀ hR).mpr (by linarith))
  have hP:0≤P:=by unfold P;nlinarith [(abs_lt.mp hVi).1,(abs_lt.mp hVi).2]
  have hP1:P≤1:=by unfold P;linarith [sq_nonneg (v.1 i)]
  have hC:=sphereRieszConstant_scaled_bounds (d:=d) (by omega)
  have hCR:0≤C:=by
    have H:0<C*R:=by linarith [hC.1]
    exact (mul_nonneg_iff_of_pos_right hR).mp H.le
  have hCR3:C≤3/R:=(le_div_iff₀ hR).mpr hC.2
  have hFI:IntegrableOn F (shellInterval ω):=(angularShellResponse_integrableOn hd hω hMargin hD hs v i).const_mul _
  have hGI:IntegrableOn G (shellInterval ω):=(shellAngularB_integrableOn hd hω hMargin hD hs i j).const_mul _
  have hBound:∀ r∈shellInterval ω,|F r-G r|≤72000*ω^2/R+12*ω+7200*ω^3/R:=by
    intro r hr
    obtain ⟨hρ,hρ1,hlo,hhi,hdh⟩:=shellParameter_bounds hd hω hMargin hD hs hr
    obtain ⟨hr0,_⟩:=shellInterval_radial_bounds hω hr
    have hrp:0<r:=by linarith
    let D:=∫ u:UnitSphere d,Real.cos (ω*R*u.1 i)*spherePotentialDr d (s/r) ⟪u.1,v.1⟫_ℝ ∂sphereProb d
    let W:=sphereAngularDz ω (s/r) i j z+ω*sphereAngularB ω (s/r) i j*Real.sin (ω*z)
    have hD' := sphereAngular_shell_radial (d:=d) (by omega) hρ hρ1 hω hlo hdh v i
    have hW := sphereAngular_shell_Dz (d:=d) (by omega) hρ hρ1 hω (show |z|≤4 from hv) hlo hhi hdh i j hij
    have hChain:=sphereAngular_chain (d:=d) (by omega) hρ hρ1 ω hij v hVi
    change angularShellResponse ω (s/r) v i i=v.1 i*D+(R/(s/r))*P*sphereAngularDz ω (s/r) i j z at hChain
    have hEq:F r-G r= -(C/r)*v.1 i*D-(C*R/s)*P*W:=by
      unfold F G W
      rw [hChain]
      field_simp [hrp.ne',hsp.ne'] <;> ring
    rw [hEq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (div_nonneg hCR hrp.le),
      abs_of_nonneg (div_nonneg (mul_nonneg hCR hR.le) hsp.le),abs_of_nonneg hP]
    have h1:C/r≤3/R:=by
      exact (div_le_self hCR hr0).trans hCR3
    have hD'':|D|≤6000*R*ω^2:=hD'
    have hW':|W|≤2*ω+1200*ω^3/R:=hW
    have H1:C/r*|v.1 i| *|D|≤(3/R)*(4/R)*(6000*R*ω^2):=
      mul_le_mul (mul_le_mul h1 hV (abs_nonneg _) (by positivity)) hD'' (abs_nonneg _) (by positivity)
    have h2:C*R/s≤6:=by
      apply (div_le_iff₀ hsp).mpr
      exact hC.2.trans (by linarith)
    have H2:(C*R/s)*P*|W|≤6*(2*ω+1200*ω^3/R):=by
      apply mul_le_mul _ hW' (abs_nonneg _) (by norm_num : (0:ℝ)≤6)
      exact (mul_le_mul h2 hP1 hP (by norm_num : (0:ℝ)≤6)).trans_eq (by ring)
    exact (add_le_add H1 H2).trans_eq (by field_simp [hR.ne'];ring)
  have hI:Integrable (F-G) (volume.restrict (shellInterval ω)):=hFI.sub hGI
  letI:IsFiniteMeasure (volume.restrict (shellInterval ω):Measure ℝ):=⟨by rw [Measure.restrict_apply_univ];exact isCompact_Icc.measure_lt_top⟩
  have H:=norm_integral_le_of_norm_le (μ:=volume.restrict (shellInterval ω))
      (integrable_const (72000*ω^2/R+12*ω+7200*ω^3/R))
      (f:=fun r=>F r-G r)
      (by
        filter_upwards [ae_restrict_mem (show MeasurableSet (shellInterval ω) from measurableSet_Icc)] with r hr
        rw [Real.norm_eq_abs]
        exact hBound r hr)
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,shellInterval_volume hω,integral_sub hFI hGI,Real.norm_eq_abs] at H
  unfold F G at H
  rw [integral_const_mul,integral_const_mul] at H
  have hGrew:C*R*ω/s*P*Real.sin (ω*z)*(∫ r in shellInterval ω,sphereAngularB ω (s/r) i j)=
      P*shellCoeff ω s i j*Real.sin (ω*z):=by unfold shellCoeff C R;ring
  rw [hGrew] at H
  refine H.trans ?_
  change (1/1000:ℝ)/ω^2*(72000*ω^2/R+12*ω+7200*ω^3/R)≤_
  calc
    _=72/R+(3/250:ℝ)/ω+(36/5:ℝ)*ω/R:=by field_simp [hω0.ne',hR.ne'];ring
    _≤100/R+1/ω+10*ω/R:=by gcongr <;> norm_num


theorem actual_shell_uniform_response {n:ℕ} (hd:256≤n+1) (b:GeometricBasis) (K:ℕ) {r₀ s L:ℝ}
    (hr:0<r₀) (hs:s∈shellWindow (n+1)) (hL:0<L) (hLd:L≤Real.sqrt ((n+1:ℕ):ℝ))
    (hfreq:∀ k∈range K,shellFrequency b k≤L)
    (hMargin:8/Real.sqrt ((n+1:ℕ):ℝ)≤1/(4000*L^2))
    (hDim:1/((n+1:ℕ):ℝ)≤1/(2000*L^2))
    (v:UnitSphere (n+1)) (j:Fin (n+1)) (hij:(0:Fin (n+1))≠j)
    (hv:|Real.sqrt ((n+1:ℕ):ℝ)*v.1 0|≤4):
    ‖convolution (classicalKernel (0:Fin (n+1))) (shellTest b r₀ K) ((r₀*s) • v.1)-
       ((1-(Real.sqrt ((n+1:ℕ):ℝ)*v.1 0)^2/((n+1:ℕ):ℝ))*
        (∑ k∈range K,shellCoeff (shellFrequency b k) s 0 j *
          Real.sin (shellFrequency b k*(Real.sqrt ((n+1:ℕ):ℝ)*v.1 0))):ℝ)‖≤300:=by
  let d:=n+1
  let R:=Real.sqrt (d:ℝ)
  let z:=R*v.1 0
  let C:=sphereRieszConstant d
  let P:=1-(v.1 0)^2
  let ω:=shellFrequency b
  have hdR:(256:ℝ)≤d:=by unfold d;exact_mod_cast hd
  have hR:0<R:=by unfold R;positivity
  have hR2:R^2=(d:ℝ):=Real.sq_sqrt (by linarith)
  have hP:1-z^2/(d:ℝ)=P:=by unfold z P;rw [mul_pow,hR2];field_simp [show (d:ℝ)≠0 by positivity] <;> ring
  have hPos:0≤s:=by linarith [(shellWindow_radius_bounds hd hs).1]
  have hsep:s<1+(1/1000:ℝ)/L^2:=by
    change 1-8/R≤s ∧ s≤1+8/R at hs
    have H:8/R≤1/(4000*L^2):=hMargin
    have H':1/(4000*L^2)<(1/1000:ℝ)/L^2:=by
      rw [show 1/(4000*L^2)=(1/4000:ℝ)/L^2 by ring]
      exact div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos hL)
    linarith [hs.2]
  have hM:∀ k∈range K,8/R≤1/(4000*(ω k)^2):=by
    intro k hk
    have H:4000*(ω k)^2≤4000*L^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos b k).le (hfreq k hk) 2) (by norm_num)
    exact hMargin.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos b k))) H)
  have hD:∀ k∈range K,1/(d:ℝ)≤1/(2000*(ω k)^2):=by
    intro k hk
    exact hDim.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos b k))) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos b k).le (hfreq k hk) 2) (by norm_num)))
  have hN:∀ k∈range K,|(-C)*(∫ r in shellInterval (ω k),(1/r)*angularShellResponse (ω k) (s/r) v 0 0)-
      P*shellCoeff (ω k) s 0 j*Real.sin (ω k*z)|≤100/R+1/(ω k)+10*(ω k)/R:=by
    intro k hk
    exact one_shell_expansion_error hd (shellFrequency_ge_one b k) (hM k hk) (hD k hk) hs v hij hv
  have H:=actual_shell_convolution_derivative (n:=n) (by omega) b K hr hPos hL hfreq hsep v (0:Fin d)
  rw [H]
  change ‖((↑(((-C)*∑ k∈range K,∫ r in shellInterval (ω k),(1/r)*angularShellResponse (ω k) (s/r) v 0 0):ℝ):ℂ))-
    (↑((1-z^2/(d:ℝ))*(∑ k∈range K,shellCoeff (ω k) s 0 j*Real.sin (ω k*z)):ℝ):ℂ)‖≤_
  rw [hP,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hBound:∑ k∈range K,|(-C)*(∫ r in shellInterval (ω k),(1/r)*angularShellResponse (ω k) (s/r) v 0 0)-
      P*(shellCoeff (ω k) s 0 j*Real.sin (ω k*z))|≤∑ k∈range K,(100/R+1/(ω k)+10*(ω k)/R):=by
    apply Finset.sum_le_sum
    intro k hk
    rw [←mul_assoc]
    exact hN k hk
  refine hBound.trans ?_
  have hSum:∑ k∈range K,ω k≤2*R:=by
    have H:=shellFrequency_sum_bound b K hL.le hfreq
    change (∑ k∈range K,ω k)≤(8/7:ℝ)*L at H
    have HH:L≤R:=hLd
    linarith
  have hK:(K:ℝ)≤2*R:=by
    have H:(K:ℝ)≤∑ k∈range K,ω k:=by
      calc
        _=∑ _k∈range K,(1:ℝ):=by simp
        _≤_:=Finset.sum_le_sum fun k _=>shellFrequency_ge_one b k
    exact H.trans hSum
  have hRec:∑ k∈range K,1/(ω k)≤1:=by
    simp only [one_div]
    exact shellFrequency_recip_sum_bound b K
  simp_rw [show ∀ k:ℕ,10*ω k/R=(10/R)*ω k from fun k=>by ring]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  calc
    _≤(K:ℝ)*(100/R)+1+(10/R)*(∑ k∈range K,ω k):=add_le_add_right (add_le_add_left hRec _) _
    _≤(2*R)*(100/R)+1+(10/R)*(2*R):=add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hK (by positivity)) _) (mul_le_mul_of_nonneg_left hSum (by positivity))
    _≤_:=by
      rw [show (2*R)*(100/R)+1+(10/R)*(2*R)=221 by field_simp [hR.ne'] <;> ring]
      norm_num

end
end R248.Actual
