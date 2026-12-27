import Caloric.ActualPlanarHarmonicExit
import Caloric.ActualPoissonRadialClose
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Actual Brownian exit from an arbitrary interior disk pole:
classical normalized Poisson density, then exact 2-sided measure
comparison on every Borel set. No assumed Harnack/density theorem.
Source-only until kernel verification. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Complex Real InnerProductSpace
set_option maxHeartbeats 4000000

theorem complexBrownianMeasure_probability {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D)(x:ℂ):
    IsProbabilityMeasure (complexBrownianMeasure D x):=by
  letI:IsProbabilityMeasure (harmonicMeasure (diskCoordinate ⁻¹' D) (diskCoordinate.symm x)):=
    ellipticMeasure_probability_all (by norm_num) (hD.preimage diskCoordinate.continuous)
      (complexChart_bounded hB) _
  unfold complexBrownianMeasure
  exact (Measure.isProbabilityMeasure_map_iff diskCoordinate.continuous.measurable.aemeasurable).mpr inferInstance

theorem complexBrownianMeasure_frontier {D:Set ℂ}(hD:IsOpen D){x:ℂ}(hx:x∈D):
    complexBrownianMeasure D x (frontier D)ᶜ=0:=by
  rw [complexBrownianMeasure,Measure.map_apply diskCoordinate.continuous.measurable
    isClosed_frontier.measurableSet.compl,preimage_compl,planarChart_frontier]
  exact ellipticMeasure_frontier_full (hD.preimage diskCoordinate.continuous)
    (show diskCoordinate.symm x∈diskCoordinate ⁻¹' D by simpa using hx)

theorem actual_complex_harmonic_closed_exit {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D){u:ℂ→ℝ}
    (hu:HarmonicOnNhd u D)(hc:ContinuousOn u (closure D)){x:ℂ}(hx:x∈D):
    u x=∫e,u e∂complexBrownianMeasure D x:=by
  obtain ⟨F,hF⟩:=ellipticContinuousOn_compact_extend hB.isCompact_closure hc
  have hLim:∀ᵐe∂complexBrownianMeasure D x,Tendsto u (𝓝[D] e) (𝓝 (F e)):=by
    filter_upwards [ae_iff.mpr (complexBrownianMeasure_frontier hD hx)] with e he
    rw [hF e he.1]
    exact ((hc e he.1).mono subset_closure).tendsto
  have hU:∀z∈D,‖u z‖≤‖F‖:=fun z hz=>by rw [←hF z (subset_closure hz)];exact F.norm_coe_le_norm z
  have H:=actual_complex_harmonic_exit_integral hD hB hu (norm_nonneg F) hU hx F
    F.continuous.measurable hLim
  rw [H]
  exact integral_congr_ae ((ae_iff.mpr (complexBrownianMeasure_frontier hD hx)).mono fun e he=>hF e he.1)

theorem ellipticRadialPoisson_harmonicOn_closed (f:ℂ→ᵇℝ){κ:ℝ}
    (hκ:0<κ)(hκ1:κ<1):
    HarmonicOnNhd (fun w=>ellipticPoisson f (κ • w)) (closedBall (0:ℂ) 1):=by
  intro w hw
  have hW:κ • w∈ball (0:ℂ) 1:=by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hκ.le]
    exact (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_zero_right] using hw) hκ.le).trans_lt
      (by simpa using hκ1)
  have hLin:AnalyticAt ℂ (fun z:ℂ=>κ • z) w:=by
    change AnalyticAt ℂ (fun z:ℂ=>(κ:ℂ)*z) w
    exact analyticAt_const.mul analyticAt_id
  have hH:=((ellipticHerglotz_analytic f) _ hW).comp hLin
  have hNear:∀ᶠz in 𝓝 w,κ • z∈ball (0:ℂ) 1:=
    (continuous_id.const_smul κ).continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hW)
  exact (harmonicAt_congr_nhds (f₂:=fun z=>(ellipticHerglotz f (κ • z)).re)
    (hNear.mono fun z hz=>ellipticPoisson_eq_re f hz)).mpr hH.harmonicAt_re

theorem actual_unit_disk_Poisson_BCF (f:ℂ→ᵇℝ){w:ℂ}(hw:w∈ball 0 1):
    (∫z,f z∂complexBrownianMeasure (ball 0 1) w)=ellipticPoisson f w:=by
  let μ:=complexBrownianMeasure (ball 0 1) w
  letI:IsProbabilityMeasure μ:=complexBrownianMeasure_probability isOpen_ball isBounded_ball w
  have hFull:∀ᵐz∂μ,z∈sphere 0 1:=by
    have H:=complexBrownianMeasure_frontier isOpen_ball hw
    rw [frontier_ball _ (by norm_num : (1:ℝ)≠0)] at H
    exact ae_iff.mpr H
  have hPcont:ContinuousAt (ellipticPoisson f) w:=(ellipticPoisson_harmonic f w hw).1.continuousAt
  by_contra hNe
  let ε:=|(∫z,f z∂μ)-ellipticPoisson f w|/3
  have hε:0<ε:=by unfold ε;exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hNe)) (by norm_num)
  obtain ⟨δ,hδ,hδMod⟩:=Metric.continuousAt_iff.mp hPcont ε hε
  let η:=δ/(‖w‖+1)
  have hη:0<η:=by unfold η;positivity
  obtain ⟨κ,hκ,hκ1,hκNear,hApprox⟩:=ellipticPoisson_uniform_radial_close f hε hη
  let u(z:ℂ):ℝ:=ellipticPoisson f (κ • z)
  have hH:HarmonicOnNhd u (closedBall 0 1):=ellipticRadialPoisson_harmonicOn_closed f hκ hκ1
  have hE:u w=∫z,u z∂μ:=actual_complex_harmonic_closed_exit isOpen_ball isBounded_ball
    (fun z hz=>hH z (ball_subset_closedBall hz))
    (by rw [closure_ball _ (by norm_num : (1:ℝ)≠0)];exact hH.continuousOn) hw
  have hI:Integrable (fun z=>u z-f z) μ:=by
    obtain ⟨F,hF⟩:=ellipticContinuousOn_compact_extend (isCompact_closedBall (0:ℂ) 1) hH.continuousOn
    exact ((F.integrable μ).sub (f.integrable μ)).congr (hFull.mono fun z hz=>by
      change F z-f z=u z-f z
      rw [hF z (sphere_subset_closedBall hz)])
  have hU:Integrable u μ:=by
    have h:=hI.add (f.integrable μ)
    exact h.congr (ae_of_all _ fun z=>by simp only [Pi.add_apply]; ring)
  have hBound:‖(∫z,u z∂μ)-(∫z,f z∂μ)‖≤ε:=by
    rw [←integral_sub hU (f.integrable μ)]
    have hB:∀ᵐz∂μ,‖u z-f z‖≤ε:=hFull.mono fun z hz=>hApprox z hz
    simpa [Measure.real,measure_univ] using
      (norm_integral_le_of_norm_le_const (μ:=μ) hB)
  have hd:dist (κ • w) w<δ:=by
    rw [dist_eq_norm,show κ • w-w=(κ-1) • w by rw [sub_smul,one_smul],norm_smul,
      Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hκ1)]
    have hD:(1-κ)*(‖w‖+1)<δ:=by
      have H:1-κ<η:=by linarith
      have H':(1-κ)*(‖w‖+1)<η*(‖w‖+1):=mul_lt_mul_of_pos_right H (by positivity)
      have hEq:η*(‖w‖+1)=δ:=by unfold η;field_simp
      rwa [hEq] at H'
    nlinarith
  have hNear:=hδMod hd
  rw [dist_eq_norm] at hNear
  rw [←hE] at hBound
  have ht:‖(∫z,f z∂μ)-ellipticPoisson f w‖≤
      ‖(∫z,f z∂μ)-u w‖+‖u w-ellipticPoisson f w‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev (∫z,f z∂μ) (u w)] at ht
  change ‖u w-ellipticPoisson f w‖<ε at hNear
  simp only [Real.norm_eq_abs] at ht hNear hBound
  unfold ε at hNear hBound
  have hPos:0 < |(∫z,f z∂μ)-ellipticPoisson f w| := abs_pos.mpr (sub_ne_zero.mpr hNe)
  linarith

theorem ellipticPoissonKernel_measurable (w:ℂ):Measurable (poissonKernel 0 w):=by
  unfold poissonKernel
  fun_prop

theorem ellipticPoisson_kernel_bounds {w z:ℂ}{τ:ℝ}
    (hτ:0≤τ)(hτ1:τ<1)(hW:‖w‖≤τ)(hz:z∈sphere 0 1):
    (1-τ)/(1+τ)≤poissonKernel 0 w z ∧ poissonKernel 0 w z≤(1+τ)/(1-τ):=by
  have hn:‖z‖=1:=by simpa [mem_sphere,dist_zero_right] using hz
  let a:=‖w‖
  have ha:0≤a:=norm_nonneg _
  have ha1:a<1:=lt_of_le_of_lt hW hτ1
  have hLo:1-a≤‖z-w‖:=by
    have H:=norm_add_le (z-w) w
    rw [sub_add_cancel,hn] at H
    linarith
  have hHi:‖z-w‖≤1+a:=by
    have H:=norm_sub_le z w
    rwa [hn] at H
  have hDen:0<‖z-w‖^2:=sq_pos_of_pos (lt_of_lt_of_le (by linarith) hLo)
  have hNum:0≤1-a^2:=by nlinarith
  have hKlo:(1-a)/(1+a)≤poissonKernel 0 w z:=by
    unfold poissonKernel
    simp only [sub_zero,hn,one_pow]
    change (1-a)/(1+a)≤(1-a^2)/‖z-w‖^2
    have hS:‖z-w‖^2≤(1+a)^2:=pow_le_pow_left₀ (norm_nonneg _) hHi 2
    calc
      (1-a)/(1+a)=(1-a^2)/(1+a)^2:=by
        field_simp [show 1+a≠0 by linarith];ring
      _≤(1-a^2)/‖z-w‖^2:=div_le_div_of_nonneg_left hNum hDen hS
  have hKhi:poissonKernel 0 w z≤(1+a)/(1-a):=by
    unfold poissonKernel
    simp only [sub_zero,hn,one_pow]
    change (1-a^2)/‖z-w‖^2≤(1+a)/(1-a)
    have hS:(1-a)^2≤‖z-w‖^2:=pow_le_pow_left₀ (by linarith) hLo 2
    calc
      (1-a^2)/‖z-w‖^2≤(1-a^2)/(1-a)^2:=
        div_le_div_of_nonneg_left hNum (sq_pos_of_pos (by linarith)) hS
      _=(1+a)/(1-a):=by
        field_simp [show 1-a≠0 by linarith];ring
  refine ⟨le_trans ?_ hKlo,hKhi.trans ?_⟩
  · apply (div_le_div_iff₀ (by linarith : 0<1+τ) (by linarith : 0<1+a)).mpr
    nlinarith
  · apply (div_le_div_iff₀ (by linarith : 0<1-a) (by linarith : 0<1-τ)).mpr
    nlinarith

theorem actual_unit_disk_Poisson_density {w:ℂ}(hw:w∈ball 0 1):
    complexBrownianMeasure (ball 0 1) w=
      diskExitComplex.withDensity (fun z=>ENNReal.ofReal (poissonKernel 0 w z)):=by
  letI:=ellipticUnitComplex_probability
  letI:IsProbabilityMeasure (complexBrownianMeasure (ball (0:ℂ) 1) w):=complexBrownianMeasure_probability isOpen_ball isBounded_ball w
  let P:=poissonKernel 0 w
  let ν:=diskExitComplex.withDensity (fun z=>ENNReal.ofReal (P z))
  have hW:‖w‖<1:=by simpa [mem_ball,dist_zero_right] using hw
  have hFull:∀ᵐz∂diskExitComplex,z∈sphere 0 1:=ae_iff.mpr diskExitComplex_full_sphere
  have hPm:Measurable P:=ellipticPoissonKernel_measurable w
  have hPnon:∀ᵐz∂diskExitComplex,0≤P z:=hFull.mono fun z hz=>ellipticPoisson_nonneg_kernel hw hz
  have hPb:∀ᵐz∂diskExitComplex,P z≤(1+‖w‖)/(1-‖w‖):=
    hFull.mono fun z hz=>(ellipticPoisson_kernel_bounds (norm_nonneg w) hW le_rfl hz).2
  letI:IsFiniteMeasure ν:=⟨by
    rw [show ν=diskExitComplex.withDensity (fun z=>ENNReal.ofReal (P z)) from rfl,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono_ae (hPb.mono fun z hz=>ENNReal.ofReal_le_ofReal hz))
      (by simp)⟩
  change complexBrownianMeasure (ball 0 1) w=ν
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  obtain ⟨F,hF⟩:=ellipticContinuousOn_compact_extend (isCompact_sphere (0:ℂ) 1)
    ((ellipticPoissonKernel_continuousOn hw).mul f.continuous.continuousOn)
  rw [actual_unit_disk_Poisson_BCF f hw]
  have hI:(∫z,f z∂ν)=∫z,P z*f z∂diskExitComplex:=by
    rw [show ν=diskExitComplex.withDensity (fun z=>ENNReal.ofReal (P z)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hPm.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (hPnon.mono fun z hz=>by
      change (ENNReal.ofReal (P z)).toReal • f z=P z*f z
      rw [ENNReal.toReal_ofReal hz,smul_eq_mul])
  have hF':∀z∈sphere (0:ℂ) 1,F z=P z*f z:=fun z hz=>hF z hz
  rw [hI,integral_congr_ae (hFull.mono fun z hz=>(hF' z hz).symm),ellipticUnitCircle_integral F]
  apply Real.circleAverage_congr_sphere
  intro z hz
  exact (hF' z (by simpa using hz)).symm

theorem actual_spatial_unit_disk_Poisson_density {x:Spatial 2}(hx:x∈ball 0 1):
    harmonicMeasure (ball 0 1) x=(unitBallExit 2).withDensity
      (fun y=>ENNReal.ofReal (poissonKernel 0 (diskCoordinate x) (diskCoordinate y))):=by
  have hDom:diskCoordinate ⁻¹' ball (0:ℂ) 1=ball (0:Spatial 2) 1:=by
    ext y
    simp [mem_ball,dist_zero_right,diskCoordinate.norm_map]
  have hX:diskCoordinate x∈ball (0:ℂ) 1:=by
    rw [←hDom] at hx
    exact hx
  have h:=actual_unit_disk_Poisson_density hX
  rw [complexBrownianMeasure,hDom,diskCoordinate.symm_apply_apply,diskExitComplex] at h
  ext E hE
  let S:=diskCoordinate.symm ⁻¹' E
  have hS:MeasurableSet S:=hE.preimage diskCoordinate.symm.continuous.measurable
  have hEq:=congrArg (fun μ:Measure ℂ=>μ S) h
  rw [Measure.map_apply diskCoordinate.continuous.measurable hS,
    withDensity_apply _ hS] at hEq
  have hPre:diskCoordinate ⁻¹' S=E:=by ext y; simp [S]
  rw [hPre] at hEq
  rw [withDensity_apply _ hE]
  rw [Measure.restrict_map diskCoordinate.continuous.measurable hS,
    lintegral_map (ellipticPoissonKernel_measurable _).ennreal_ofReal
      diskCoordinate.continuous.measurable,hPre] at hEq
  exact hEq

theorem actual_spatial_disk_Poisson_comparison {x:Spatial 2}{τ:ℝ}
    (hτ:0≤τ)(hτ1:τ<1)(hx:‖x‖≤τ){E:Set (Spatial 2)}(hE:MeasurableSet E):
    ((1-τ)/(1+τ))*(unitBallExit 2 E).toReal≤(harmonicMeasure (ball 0 1) x E).toReal ∧
    (harmonicMeasure (ball 0 1) x E).toReal≤((1+τ)/(1-τ))*(unitBallExit 2 E).toReal:=by
  let ν:=unitBallExit 2
  letI:IsProbabilityMeasure ν:=ellipticMeasure_probability_all (by norm_num)
    isOpen_ball isBounded_ball (0:Spatial 2)
  letI:IsProbabilityMeasure (harmonicMeasure (ball (0:Spatial 2) 1) x):=
    ellipticMeasure_probability_all (by norm_num) isOpen_ball isBounded_ball x
  have hX:x∈ball (0:Spatial 2) 1:=by simpa [mem_ball,dist_zero_right] using hx.trans_lt hτ1
  have hFull:∀ᵐy∂ν,y∈sphere 0 1:=ae_iff.mpr (unitBallExit_full_sphere 2)
  have hBounds:∀ᵐy∂ν,((1-τ)/(1+τ))≤poissonKernel 0 (diskCoordinate x) (diskCoordinate y) ∧
      poissonKernel 0 (diskCoordinate x) (diskCoordinate y)≤((1+τ)/(1-τ)):=by
    filter_upwards [hFull] with y hy
    have hY:diskCoordinate y∈sphere (0:ℂ) 1:=by simpa using planarCoordinate_sphere.mpr hy
    exact ellipticPoisson_kernel_bounds hτ hτ1 (by simpa using hx) hY
  have hLow:ENNReal.ofReal ((1-τ)/(1+τ))*ν E≤harmonicMeasure (ball 0 1) x E:=by
    rw [actual_spatial_unit_disk_Poisson_density hX,withDensity_apply _ hE]
    calc
      _=∫⁻ y,ENNReal.ofReal ((1-τ)/(1+τ)) ∂(ν.restrict E):=by rw [lintegral_const,Measure.restrict_apply_univ]
      _≤_:=lintegral_mono_ae ((ae_restrict_of_ae hBounds).mono fun y hy=>ENNReal.ofReal_le_ofReal hy.1)
  have hHigh:harmonicMeasure (ball 0 1) x E≤ENNReal.ofReal ((1+τ)/(1-τ))*ν E:=by
    rw [actual_spatial_unit_disk_Poisson_density hX,withDensity_apply _ hE]
    calc
      _≤∫⁻ y,ENNReal.ofReal ((1+τ)/(1-τ)) ∂(ν.restrict E):=
        lintegral_mono_ae ((ae_restrict_of_ae hBounds).mono fun y hy=>ENNReal.ofReal_le_ofReal hy.2)
      _=_:=by rw [lintegral_const,Measure.restrict_apply_univ]
  have hL:=ENNReal.toReal_mono (measure_ne_top _ _) hLow
  have hH:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hHigh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (by linarith) (by positivity) : 0≤(1-τ)/(1+τ))] at hL
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (by positivity) (by linarith) : 0≤(1+τ)/(1-τ))] at hH
  exact ⟨hL,hH⟩

#print axioms complexBrownianMeasure_probability
#print axioms actual_complex_harmonic_closed_exit
#print axioms actual_unit_disk_Poisson_BCF
#print axioms actual_unit_disk_Poisson_density
#print axioms actual_spatial_unit_disk_Poisson_density
#print axioms ellipticPoisson_kernel_bounds
#print axioms actual_spatial_disk_Poisson_comparison
end Caloric.Actual
