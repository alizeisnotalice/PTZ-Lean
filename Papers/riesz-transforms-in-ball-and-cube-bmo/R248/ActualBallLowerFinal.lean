import R248.ActualBallLower
namespace R248.Actual
open Real MeasureTheory Filter Set Finset Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

lemma sphereBallArea_eq {d:ℕ} (hd:0<d):
    sphereArea d=(d:ℝ)*regionVolume (geometricRegion .ball (0:Space d) 1):=by
  rw [sphereArea_eq]
  unfold regionVolume geometricRegion
  haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  change (d:ℝ)*(volume (ball (0:Space d) 1)).toReal=(d:ℝ)*(volume (closedBall (0:Space d) 1)).toReal
  rw [EuclideanSpace.volume_ball,EuclideanSpace.volume_closedBall]

lemma shellBallAnnulus_in_window {d:ℕ} (hd:256≤d) {s:ℝ} (hs:s∈Icc (1-1/(d:ℝ)) 1):
    s∈shellWindow d:=by
  have hdR:(256:ℝ)≤d:=by exact_mod_cast hd
  have hd0:0<(d:ℝ):=by linarith
  have hR:0<Real.sqrt (d:ℝ):=Real.sqrt_pos.mpr hd0
  have hR2:=Real.sq_sqrt hd0.le
  have hR1:1≤Real.sqrt (d:ℝ):=(Real.le_sqrt (by norm_num) hd0.le).mpr (by linarith)
  have hD:1/(d:ℝ)≤8/Real.sqrt (d:ℝ):=(div_le_div_iff₀ hd0 hR).mpr (by nlinarith)
  exact ⟨by linarith [hs.1,hD],by linarith [hs.2,show 0≤8/Real.sqrt (d:ℝ) by positivity]⟩

theorem shellBall_lower_large {d:ℕ} (hd:ShellDimensionGood d)
    (hE:0≤lacunaryUniversal*Real.sqrt (shellCount d)-600) (p:OscExponent):
    ENNReal.ofReal (sphereDensityConst*Real.pi/4*(lacunaryUniversal*Real.sqrt (shellCount d)-600))≤
      fullRieszNorm (by have h:=hd.1;omega :d>0) .ball p (⟨0,by have h:=hd.1;omega⟩:Fin d) :=by
  have hd0:0<d:=by have h:=hd.1;omega
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd0.ne'
  let d:=n+1
  let b:=GeometricBasis.ball
  let K:=shellCount d
  let L:=shellFrequencyCap d
  let S:=geometricRegion b (0:Space d) 1
  let f:=shellInput (n:=n) b K (r₀:=1) one_pos
  let g:=riesz (0:Fin d) f
  let m:=localMean S g
  let C:=convolution (classicalKernel (0:Fin d)) (shellTest b 1 K)
  let F:Space d→ℝ:=S.indicator (fun x=>‖C x-m‖)
  let U:=sphereDensityConst*Real.pi/2*(lacunaryUniversal*Real.sqrt K-600)
  have hD:(256:ℕ)≤d:=hd.1
  have hdR:(256:ℝ)≤d:=by exact_mod_cast hD
  have hD0:0<(d:ℝ):=by linarith
  have hU0:0≤U:=mul_nonneg (div_nonneg (mul_nonneg sphereDensityConst_pos.le Real.pi_pos.le) (by norm_num)) hE
  have ⟨hL,hLd,hLm,hDim,hLs⟩:=shell_dimension_parameters hd
  have hFreq:∀ k∈range K,shellFrequency b k≤L:=fun k hk=>shellCount_frequency (by omega) hd.2.2.1 b hk
  have hsep:1<1+(1/1000:ℝ)/L^2:=by linarith [show 0<(1/1000:ℝ)/L^2 by positivity]
  have hS:MeasurableSet S:=(geometricRegion_closed b (0:Space d) 1).measurableSet
  have hP:=region_volume_pos_finite b (0:Space d) 1 one_pos
  have hVol:0<regionVolume S:=ENNReal.toReal_pos hP.1.ne' hP.2.ne
  have hOff:=shellInput_off_support (n:=n) b K (r₀:=1) one_pos hL hFreq hsep
  have hEq:F=ᵐ[volume] S.indicator (fun x=>‖centeredCoord S g x‖):=by
    filter_upwards [hOff] with x hx
    by_cases hxS:x∈S
    · have hxN:‖x‖≤1:=by simpa [S,b,geometricRegion,mem_closedBall,dist_eq_norm] using hxS
      change F x=S.indicator (fun x=>‖centeredCoord S g x‖) x
      unfold F
      rw [indicator_of_mem hxS,indicator_of_mem hxS]
      change ‖C x-m‖=‖g x-m‖
      have h:=hx (by simpa using hxN)
      change g x=C x at h
      rw [h]
    · simp [F,indicator_of_notMem hxS]
  have hFi:Integrable F volume:=((integrable_indicator_iff hS).mpr (centeredCoord_integrable_restrict S hP.2 g).norm).congr hEq.symm
  have hFI:(∫ x,F x)=∫ x in S,‖centeredCoord S g x‖:=by rw [integral_congr_ae hEq,integral_indicator hS]
  have hOsc:localOscillation .one S (fun _:Fin 1=>g)=(regionVolume S)⁻¹*(∫ x,F x):=by
    unfold localOscillation oscillationSq
    simp_rw [Fin.sum_univ_one,Real.sqrt_sq (norm_nonneg _)]
    rw [←hFI]
  have hSlice:=spherePolar_slice_integrable hd0 hFi
  let A:=Icc (1-1/(d:ℝ)) 1
  have hApos:0<1-1/(d:ℝ):=sub_pos.mpr ((div_lt_iff₀ hD0).mpr (by linarith))
  have hAs:A⊆Ioi 0:=fun s hs=>hApos.trans_le hs.1
  have hSliceA:∀ᵐ r∂volume.restrict A,Integrable (fun u:UnitSphere d=>F (r • u.1)) (sphereProb d):=
    ae_mono (Measure.restrict_mono hAs le_rfl) hSlice
  have hPoint:∀ᵐ r∂volume.restrict A,U≤∫ u:UnitSphere d,F (r • u.1) ∂sphereProb d:=by
    filter_upwards [hSliceA,ae_restrict_mem (show MeasurableSet A from measurableSet_Icc)] with r hri hrA
    have hr0:0<r:=hAs hrA
    have hrW:=shellBallAnnulus_in_window hD hrA
    have hFS:∀ u:UnitSphere d,F (r • u.1)=‖C (r • u.1)-m‖:=by
      intro u
      have hmem:r • u.1∈S:=by
        change dist (r • u.1) (0:Space d)≤1
        rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,sphere_unit_norm u,mul_one]
        exact hrA.2
      exact indicator_of_mem hmem _
    simp_rw [hFS] at hri ⊢
    let j:Fin d:=⟨1,by omega⟩
    have hij:(0:Fin d)≠j:=by intro H;have H':(0:Fin d).val=j.val:=congrArg Fin.val H;norm_num [j] at H'
    let coeff:=fun k=>shellCoeff (shellFrequency b k) r 0 j
    have hMargin:∀ k∈range K,8/Real.sqrt (d:ℝ)≤1/(4000*(shellFrequency b k)^2):=by
      intro k hk
      exact hLm.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos b k)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos b k).le (hFreq k hk) 2) (by norm_num)))
    have hD':∀ k∈range K,1/(d:ℝ)≤1/(2000*(shellFrequency b k)^2):=by
      intro k hk
      exact hDim.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos b k)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos b k).le (hFreq k hk) 2) (by norm_num)))
    have hco (k:ℕ) (hk:k∈range K):1/2000≤coeff k ∧ coeff k≤3/10:=
      shellCoeff_bounds hD (shellFrequency_ge_one b k) (hMargin k hk) (hD' k hk) hrW hij
    have hApp:∀ u:UnitSphere d,|Real.sqrt (d:ℝ)*u.1 (0:Fin d)|≤Real.pi→
      ‖C (r • u.1)-(((1-(Real.sqrt (d:ℝ)*u.1 0)^2/(d:ℝ))*frozenLacunary K coeff (Real.sqrt (d:ℝ)*u.1 0)):ℝ)‖≤300:=by
      intro u hu
      have H:=actual_shell_uniform_response hD b K (r₀:=1) one_pos hrW hL hLd hFreq hLm hDim u j hij (hu.trans Real.pi_lt_four.le)
      change _≤_ at H
      unfold frozenLacunary R248.Lacunary.lacunarySinSum coeff
      have hω:∀ k:ℕ,shellFrequency b k=(((8:ℕ)^(k+1):ℝ)):=by intro k;unfold b shellFrequency;norm_num
      simp_rw [hω] at H ⊢
      simpa [C,d,one_mul] using H
    have H:=sphereWindow_lacunary_lower (by omega :64≤d) (0:Fin d) K coeff
      (by norm_num : (0:ℝ)<1/2000) (by norm_num : (0:ℝ)<3/10) (E:=300) (by norm_num)
      (fun k hk=>(hco k hk).1) (fun k hk=>(hco k hk).2) (fun u=>C (r • u.1)) m hri hApp
    change U≤_
    unfold U lacunaryUniversal at *
    convert H using 1 <;> ring
  have hOuter:=spherePolar_outer_integrable hd0 hFi
  let J:=fun r:ℝ=>r^(d-1)*(∫ u:UnitSphere d,F (r • u.1) ∂sphereSurface d)
  have hJo:IntegrableOn J (Ioi 0):=hOuter
  have hJ:IntegrableOn J A:=hJo.mono_set hAs
  have hLo:IntegrableOn (fun r:ℝ=>r^(d-1)*(sphereArea d*U)) A:=(continuous_id.pow _ |>.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have hCmp:∫ r in A,r^(d-1)*(sphereArea d*U)≤∫ r in A,J r:=by
    apply integral_mono_ae hLo hJ
    filter_upwards [hPoint,ae_restrict_mem (show MeasurableSet A from measurableSet_Icc)] with r hr hrA
    unfold J
    rw [sphereSurface_integral_eq hd0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (sphereArea_pos hd0).le) (pow_nonneg (hAs hrA).le _)
  have hJ0:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] J:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le _) (integral_nonneg (fun u=>indicator_nonneg (fun _ _=>norm_nonneg _) _))
  have hBig:=setIntegral_mono_set hJo hJ0 (Eventually.of_forall hAs)
  have hp:=sphere_polar_integral_radial_first hd0 hFi
  have hAU:0≤sphereArea d*U:=mul_nonneg (sphereArea_pos hd0).le hU0
  rw [integral_mul_const] at hCmp
  have hMass:=ballAnnulus_radial_mass (by omega:d≥2)
  have hArea:sphereArea d=(d:ℝ)*regionVolume S:=sphereBallArea_eq hd0
  have hMain:(regionVolume S)*(U/2)≤∫ x,F x:=by
    have H:=mul_le_mul_of_nonneg_right hMass (mul_nonneg hVol.le hU0)
    rw [hp]
    change _≤∫ r in Ioi (0:ℝ),J r
    apply le_trans _ (hCmp.trans hBig)
    rw [hArea]
    change (regionVolume S)*(U/2)≤(∫ r in A,r^(d-1))*((d:ℝ)*regionVolume S*U)
    convert H using 1 <;> ring
  have hMain':U/2≤localOscillation .one S (fun _:Fin 1=>g):=by
    rw [hOsc,←div_eq_inv_mul]
    apply (le_div_iff₀ hVol).mpr
    simpa [mul_comm] using hMain
  have hP':U/2≤localOscillation p S (fun _:Fin 1=>g):=by
    cases p
    · exact hMain'
    · exact hMain'.trans (finite_local_osc_one_le_two S hP.1 hP.2 _)
  have hTransfer:=supported_L2_actual_extension hd0 b p (0:Fin d) 0 ⟨1,one_pos⟩ f
    (shellInput_bounded b K one_pos) (shellInput_support b K one_pos)
  apply le_trans _ hTransfer
  apply ENNReal.ofReal_le_ofReal
  change _≤localOscillation p S (fun _:Fin 1=>g)
  unfold U at hP'
  convert hP' using 1 <;> ring

theorem ball_lower_eventually:
    ∀ᶠ d:ℕ in atTop, ∀ hd:0<d,∀ p:OscExponent,
      ENNReal.ofReal ((sphereDensityConst*Real.pi*sharpLowerCoeff/8)*Real.sqrt (Real.log ((d:ℝ)+2)))≤
        fullRieszNorm hd .ball p ⟨0,hd⟩ :=by
  filter_upwards [shell_large_error_absorb 600 (by norm_num)] with d h
  intro hd p
  have H:=shellBall_lower_large h.1 h.2.1 p
  apply le_trans _ H
  apply ENNReal.ofReal_le_ofReal
  have M:=mul_le_mul_of_nonneg_left h.2.2 (show 0≤sphereDensityConst*Real.pi/4 from div_nonneg (mul_nonneg sphereDensityConst_pos.le Real.pi_pos.le) (by norm_num))
  convert M using 1 <;> ring

#print axioms ball_lower_eventually
end
end R248.Actual
