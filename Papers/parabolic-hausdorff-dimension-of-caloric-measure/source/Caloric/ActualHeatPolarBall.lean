import Caloric.ActualSurvivalDensity
import Caloric.ActualHeatKernel

/-! Actual heat-polar ball estimate, via the already verified
physical exited heat convolution. Away from zero elapsed time,
all true caloric exit laws satisfy a local r^n upper ball bound.
Use the true previously checked pointwise exited heat convolution
upper bound, without assuming a Hausdorff-capacity criterion.
Source-only until next sole lane. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1800000

def actualPolarPrefactor (n:ℕ)(a:ℝ):ℝ:=(4*π*a)^(-(n:ℝ)/2)
def actualPolarKernelC (n:ℕ):ℝ:=(12*π)^(-(n:ℝ)/2)*exp (-1)

theorem actualPolarKernelC_pos (n:ℕ):0<actualPolarKernelC n:=by
  unfold actualPolarKernelC
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (exp_pos _)

theorem actualPolarPrefactor_pos (n:ℕ){a:ℝ}(ha:0<a):0<actualPolarPrefactor n a:=by
  unfold actualPolarPrefactor
  exact Real.rpow_pos_of_pos (by positivity) _

theorem actual_heat_lag_lower {n:ℕ}{x:Spatial n}{r u:ℝ}
    (hr:0<r)(hL:r^2≤u)(hU:u≤3*r^2)(hx:‖x‖≤2*r):
    actualPolarKernelC n/(r^n)≤heatKernel x u:=by
  have hu:0<u:=(sq_pos_of_pos hr).trans_le hL
  rw [heatKernel,if_pos hu]
  have hP:0<4*π*u:=by positivity
  have hB:4*π*u≤12*π*r^2:=by
    calc
      _≤(4*π)*(3*r^2):=mul_le_mul_of_nonneg_left hU (by positivity)
      _=_:=by ring
  have hn:-(n:ℝ)/2≤0:=by linarith [show 0≤(n:ℝ) from Nat.cast_nonneg n]
  have hPref: (12*π*r^2)^(-(n:ℝ)/2)≤(4*π*u)^(-(n:ℝ)/2):=
    Real.rpow_le_rpow_of_nonpos hP hB hn
  have hSq:‖x‖^2≤(2*r)^2:=pow_le_pow_left₀ (norm_nonneg _) hx _
  have hExp: -1≤ -‖x‖^2/(4*u):=by
    apply (le_div_iff₀ (by positivity :0<4*u)).mpr
    nlinarith
  have he:(12*π*r^2)^(-(n:ℝ)/2)=(12*π)^(-(n:ℝ)/2)/(r^n):=by
    rw [Real.mul_rpow (by positivity) (sq_nonneg r),←Real.rpow_natCast_mul hr.le]
    have hEx:(2:ℝ)*(-(n:ℝ)/2)=-(n:ℝ):=by ring
    rw [show ((2:ℕ):ℝ)=2 by norm_num,hEx,Real.rpow_neg hr.le,Real.rpow_natCast]
    exact (div_eq_mul_inv _ _).symm
  calc
    _=(12*π*r^2)^(-(n:ℝ)/2)*exp (-1):=by rw [he];unfold actualPolarKernelC;ring
    _≤_:=mul_le_mul hPref (exp_le_exp.mpr hExp) (exp_pos _).le (Real.rpow_nonneg (by positivity) _)

theorem actual_heat_lag_upper {n:ℕ}(x:Spatial n){a u:ℝ}(ha:0<a)(h:a≤u):
    heatKernel x u≤actualPolarPrefactor n a:=by
  have hu:=ha.trans_le h
  apply (heatKernel_le_prefactor x hu).trans
  unfold actualPolarPrefactor
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul_of_nonneg_left h (by positivity)) (by linarith [show 0≤(n:ℝ) from Nat.cast_nonneg n])

theorem actual_elapsed_exit_ball_power {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hΩC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω)
    (a:ℝ)(ha:0<a)(w:SpaceTime n)(hs:a≤timeValue w.2){r:ℝ}(hr:0<r):
    elapsedExitMeasure (wienerMeasure n) c Ω z (ball w r)≤
      ENNReal.ofReal (actualPolarPrefactor n a/actualPolarKernelC n*r^n):=by
  let P:=wienerMeasure n
  let μ:=elapsedExitMeasure P c Ω z
  let S:=ball w r
  let B:=ball w.1 r
  let t:ℝ≥0:=Real.toNNReal (timeValue w.2+2*r^2)
  have ht:0<t:=Real.toNNReal_pos.mpr (by nlinarith [ha,hs,sq_nonneg r])
  have htR:(t:ℝ)=timeValue w.2+2*r^2:=Real.coe_toNNReal _
    (by nlinarith [ha,hs,sq_nonneg r])
  let L:=ENNReal.ofReal (actualPolarKernelC n/r^n)
  let U:=ENNReal.ofReal (actualPolarPrefactor n a)
  have hL0:L≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos (actualPolarKernelC_pos n) (pow_pos hr _)))
  have hLT:L≠⊤:=ENNReal.ofReal_ne_top
  have hLower(y:Spatial n)(hy:y∈B):L*μ S≤exitConvolution μ (t:ℝ) y:=by
    have hPoint(v:SpaceTime n)(hv:v∈S):L≤ENNReal.ofReal
        (heatKernel (y-v.1) ((t:ℝ)-timeValue v.2)):=by
      have hvD:dist v w<r:=hv
      rw [parabolic_dist,max_lt_iff] at hvD
      have hTime:|timeValue v.2-timeValue w.2|<r^2:=
        (sqrt_abs_lt_iff hr).1 hvD.2
      have hTimeB:=abs_lt.mp hTime
      have hYL:‖y-v.1‖≤2*r:=by
        have hD:=dist_triangle y w.1 v.1
        rw [dist_comm w.1 v.1,dist_eq_norm y v.1,dist_eq_norm y w.1,dist_eq_norm v.1 w.1] at hD
        have hyR:‖y-w.1‖<r:=by
          have h:dist y w.1<r:=hy
          rwa [dist_eq_norm] at h
        exact hD.trans (by linarith [hvD.1,hyR])
      apply ENNReal.ofReal_le_ofReal
      apply actual_heat_lag_lower hr
      · rw [htR];linarith [hTimeB.2]
      · rw [htR];linarith [hTimeB.1]
      · exact hYL
    calc
      _=∫⁻v in S,L∂μ:=by rw [setLIntegral_const]
      _≤∫⁻v in S,ENNReal.ofReal (heatKernel (y-v.1) ((t:ℝ)-timeValue v.2))∂μ:=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun _ hv=>hPoint _ hv)
      _≤_:=lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
  have hUpper:exitConvolution μ (t:ℝ) w.1≤U:=by
    exact (exitConvolution_le_heatWeight (wienerLaw_actual n) (c:=c) hΩ hΩC hz ht w.1).trans
      (ENNReal.ofReal_le_ofReal (actual_heat_lag_upper w.1 ha (by rw [htR];nlinarith [hs,sq_nonneg r])))
  have hMass:L*μ S≤U:=(hLower w.1 (mem_ball_self hr)).trans hUpper
  have hDiv:μ S≤L⁻¹*U:=by
    calc
      _=L⁻¹*(L*μ S):=by rw [←mul_assoc,ENNReal.inv_mul_cancel hL0 hLT,one_mul]
      _≤_:=mul_le_mul_right hMass _
  refine hDiv.trans_eq ?_
  unfold L U
  rw [←ENNReal.ofReal_inv_of_pos (div_pos (actualPolarKernelC_pos n) (pow_pos hr _)),
    ←ENNReal.ofReal_mul (inv_nonneg.mpr (div_nonneg (actualPolarKernelC_pos n).le (pow_nonneg hr.le _)))]
  congr 1
  field_simp [(actualPolarKernelC_pos n).ne',ne_of_gt (pow_pos hr n)] <;> ring

end Caloric.Actual
