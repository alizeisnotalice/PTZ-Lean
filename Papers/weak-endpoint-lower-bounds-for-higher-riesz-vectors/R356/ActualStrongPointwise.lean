import R356.ActualBallInverseMean
import R356.ActualWeakLower
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2400000

def ballTest (d:ℕ):Space d→ℝ:=(closedBall 0 1).indicator (fun _=>1)

def ballConv {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  ∫ y in closedBall (0:Space d) 1,higherKernel k P (x-y)

lemma ballTrunc_eq_conv {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    {x:Space d} {ε:ℝ} (hx:ε+1<‖x‖):
    higherTrunc k P (ballTest d) ε x=ballConv k P x:=by
  unfold higherTrunc ballConv ballTest
  rw [←integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases h:y∈closedBall (0:Space d) 1
  · have hY:‖y‖≤1:=by simpa [mem_closedBall,dist_zero_right] using h
    have hN:‖x‖≤‖x-y‖+‖y‖:=by simpa using norm_add_le (x-y) y
    have hε:ε<‖x-y‖:=by linarith
    simp [indicator_of_mem h,indicator_of_mem (Set.mem_Ioi.mpr hε),one_smul]
  · simp [h]

lemma ballPV_eq_conv {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    {x:Space d} (hx:1<‖x‖):
    higherPV k P (ballTest d) x=ballConv k P x:=by
  unfold higherPV
  have hEq:(fun ε:ℝ=>higherTrunc k P (ballTest d) ε x)=ᶠ[𝓝[>] (0:ℝ)] (fun _=>ballConv k P x):=by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hx))] with ε hε
    exact ballTrunc_eq_conv k P (by have h:ε<‖x‖-1:=hε;linarith)
  exact (tendsto_const_nhds.congr' hEq.symm).limUnder_eq

lemma ballConv_integrable {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) {P:ι→Space d→ℝ} (hP:∀ i,Continuous (P i))
    {x:Space d} (hx:1<‖x‖):
    IntegrableOn (fun y:Space d=>higherKernel k P (x-y)) (closedBall 0 1):=by
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
  intro y hy
  have hY:‖y‖≤1:=by simpa [mem_closedBall,dist_zero_right] using hy
  have hNZ:x-y≠0:=by
    intro h
    rw [sub_eq_zero.mp h] at hx
    linarith
  exact ((higherKernel_continuousAt k hP hNZ).comp ((continuous_const.sub continuous_id).continuousAt)).continuousWithinAt

lemma higherKernel_vector_polar {d k:ℕ} {ι:Type*} [Fintype ι] {P:ι→Space d→ℝ} (hP:∀ i,SphereHom k (P i))
    {r:ℝ} (hr:0<r) (v:UnitSphere d):
    higherKernel k P (r • v.1)=(R356.kernelConst d k/r^d) • polyVector P v.1:=by
  rw [higherKernel,polyVector_scale hP hr,smul_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,sphere_unit_norm,mul_one,pow_add]
  congr 1
  field_simp [hr.ne'];ring

/-- The actual vector convolution of the unit-ball test obeys the physical
zonal lower bound for every point outside a dimension-independent radius. -/
theorem ballConv_norm_lower {d k:ℕ} [Fact (0<d)] (hd:3≤d) (hk:0<k) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (x:Space d) (hx:strongRadius k≤‖x‖):
    R356.weakLowerBound d k/2*‖x‖^(-(d:ℝ))≤‖ballConv k (harmY b) x‖:=by
  let r:=‖x‖
  have hr:1<r:=(by norm_num : (1:ℝ)<3).trans_le ((strongRadius_ge_three k).trans hx)
  have hr0:0<r:=zero_lt_one.trans hr
  let u:UnitSphere d:=⟨r⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr0),show ‖x‖=r from rfl,inv_mul_cancel₀ hr0.ne'])⟩
  have hX:x=r • u.1:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ hr0.ne',one_smul]
  let v:=polyVector (harmY b) u.1
  have hv:‖v‖=1:=actual_normalized_vector_norm (by omega) b u
  have hCore (y:Space d) (hy:y∈closedBall (0:Space d) 1):
      R356.kernelConst d k/2*‖x-y‖^(-(d:ℝ))≤⟪v,higherKernel k (harmY b) (x-y)⟫_ℝ:=by
    have hy':‖y‖≤1:=by simpa [mem_closedBall,dist_zero_right] using hy
    obtain ⟨w,he,hw⟩:=zonal_positive_ball (by omega:2≤d) hk b hx u hy'
    have hNorm:0<‖x-y‖:=by
      have H:=norm_add_le (x-y) y
      rw [sub_add_cancel] at H
      change 1<‖x‖ at hr
      linarith
    have hE:x-y=‖x-y‖ • w.1:=by rw [←hX] at he;exact he
    conv_rhs=>rw [hE,higherKernel_vector_polar (fun i=>(harmY_harmonic b i).1) hNorm,real_inner_smul_right]
    change _≤(R356.kernelConst d k/‖x-y‖^d)*zonalPoly b u w.1
    rw [Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
    calc
      _=(R356.kernelConst d k/‖x-y‖^d)*(1/2):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hw (div_nonneg (R356.kernelConst_pos (by omega) hk).le (by positivity))
  have hInt:=ballConv_integrable k (fun i=>(harmY_harmonic b i).1.smooth.continuous) (show 1<‖x‖ from hr)
  have hInnerInt:IntegrableOn (fun y=>⟪v,higherKernel k (harmY b) (x-y)⟫_ℝ) (closedBall 0 1):=
    (innerSL ℝ v).integrable_comp hInt
  have hIntL:IntegrableOn (fun y:Space d=>R356.kernelConst d k/2*‖x-y‖^(-(d:ℝ))) (closedBall 0 1):=by
    rw [hX]
    exact ((inverse_power_contOn hr u).integrableOn_compact (isCompact_closedBall _ _)).const_mul _
  have hCompare:=setIntegral_mono_on hIntL hInnerInt measurableSet_closedBall hCore
  have hMean:=inverse_ball_mean_lower hd hr u
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp (by omega)
  have hVol:volume.real (closedBall (0:Space d) 1)=R248.Actual.sphereArea d/d:=by
    rw [R248.Actual.sphereArea_eq]
    have hEq:volume (closedBall (0:Space d) 1)=volume (ball (0:Space d) 1):=by
      rw [EuclideanSpace.volume_closedBall,EuclideanSpace.volume_ball]
    unfold Measure.real
    rw [hEq]
    field_simp [show (d:ℝ)≠0 by positivity]
  calc
    _=(R356.kernelConst d k/2)*(volume.real (closedBall (0:Space d) 1)*r^(-(d:ℝ))):=by
      rw [hVol,←actual_kernel_const_area (by omega) hk]
      ring
    _≤(R356.kernelConst d k/2)*(∫ y in closedBall (0:Space d) 1,‖r • u.1-y‖^(-(d:ℝ))):=
      mul_le_mul_of_nonneg_left hMean (div_nonneg (R356.kernelConst_pos (by omega:0<d) hk).le (by norm_num))
    _=(∫ y in closedBall (0:Space d) 1,R356.kernelConst d k/2*‖x-y‖^(-(d:ℝ))):=by rw [integral_const_mul,←hX]
    _≤_:=hCompare
    _=⟪v,ballConv k (harmY b) x⟫_ℝ:=by
      unfold ballConv
      exact ((innerSL ℝ v).integral_comp_comm hInt)
    _≤|⟪v,ballConv k (harmY b) x⟫_ℝ|:=le_abs_self _
    _≤‖v‖*‖ballConv k (harmY b) x‖:=abs_real_inner_le_norm _ _
    _=_:=by rw [hv,one_mul]

end
end R356.Actual
