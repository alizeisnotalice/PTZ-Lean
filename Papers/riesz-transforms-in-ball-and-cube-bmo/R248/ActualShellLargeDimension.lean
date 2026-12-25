import R248.ActualShellCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace R248.Actual
open Real Filter Finset
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

def shellFrequencyCap (d:ℕ):ℝ:=(d:ℝ)^((1:ℝ)/8)

def ShellDimensionGood (d:ℕ):Prop:=
  256≤d ∧ 32*Real.log 8≤Real.log (d:ℝ) ∧ 16*Real.log Real.pi≤Real.log (d:ℝ) ∧
  32000≤(d:ℝ)^((1:ℝ)/4)

theorem shell_dimension_eventually:∀ᶠ d:ℕ in atTop,ShellDimensionGood d:=by
  have hLog:Tendsto (fun d:ℕ=>Real.log (d:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQuarter:Tendsto (fun d:ℕ=>(d:ℝ)^((1:ℝ)/4)) atTop atTop:=
    (tendsto_rpow_atTop (by norm_num : 0<(1/4:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (256:ℕ),hLog.eventually_ge_atTop (32*Real.log 8),
    hLog.eventually_ge_atTop (16*Real.log Real.pi),hQuarter.eventually_ge_atTop 32000] with d hd h1 h2 h3
  exact ⟨hd,h1,h2,h3⟩

theorem shell_dimension_parameters {d:ℕ} (hd:ShellDimensionGood d):
    0<shellFrequencyCap d ∧ shellFrequencyCap d≤Real.sqrt (d:ℝ) ∧
      8/Real.sqrt (d:ℝ)≤1/(4000*(shellFrequencyCap d)^2) ∧
      1/(d:ℝ)≤1/(2000*(shellFrequencyCap d)^2) ∧
      1+8/Real.sqrt (d:ℝ)<1+(1/1000:ℝ)/(shellFrequencyCap d)^2:=by
  let U:ℝ:=(d:ℝ)^((1:ℝ)/4)
  have hD:(256:ℝ)≤d:=by exact_mod_cast hd.1
  have hD0:0<(d:ℝ):=by linarith
  have hU:32000≤U:=hd.2.2.2
  have hUp:0<U:=by linarith
  have hL:0<shellFrequencyCap d:=Real.rpow_pos_of_pos hD0 _
  have hL2:(shellFrequencyCap d)^2=U:=by
    unfold shellFrequencyCap U
    rw [←Real.rpow_natCast,←Real.rpow_mul hD0.le]
    norm_num
  have hU2:U^2=Real.sqrt (d:ℝ):=by
    unfold U
    rw [←Real.rpow_natCast,←Real.rpow_mul hD0.le,Real.sqrt_eq_rpow]
    norm_num
  have hU4:U^4=(d:ℝ):=by
    unfold U
    rw [←Real.rpow_natCast,←Real.rpow_mul hD0.le]
    norm_num
  have hCap:shellFrequencyCap d≤Real.sqrt (d:ℝ):=by
    unfold shellFrequencyCap
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤(d:ℝ)) (by norm_num)
  have hM:8/Real.sqrt (d:ℝ)≤1/(4000*(shellFrequencyCap d)^2):=by
    rw [hL2,←hU2]
    apply (div_le_div_iff₀ (sq_pos_of_pos hUp) (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) hUp.le]
  have hD':1/(d:ℝ)≤1/(2000*(shellFrequencyCap d)^2):=by
    rw [hL2,←hU4]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H1:1≤U:=by linarith
    have H2:U^2≤U^4:=pow_le_pow_right₀ H1 (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) hUp.le]
  have hS:1+8/Real.sqrt (d:ℝ)<1+(1/1000:ℝ)/(shellFrequencyCap d)^2:=by
    apply add_lt_add_left (hM.trans_lt ?_) _
    rw [hL2,show 1/(4000*U)=(1/4000:ℝ)/U by ring]
    exact div_lt_div_of_pos_right (by norm_num) hUp
  exact ⟨hL,hCap,hM,hD',hS⟩

def lacunaryUniversal:ℝ:=(1/2000:ℝ)^3/(Real.sqrt 6*(3/10:ℝ)^2)

def sharpLowerCoeff:ℝ:=lacunaryUniversal/Real.sqrt (64*Real.log 8)

theorem sharpLowerCoeff_pos:0<sharpLowerCoeff:=by
  unfold sharpLowerCoeff lacunaryUniversal
  have H:0<Real.log 8:=Real.log_pos (by norm_num)
  positivity

theorem shell_lacunary_sqrt_lower {d:ℕ} (hd:ShellDimensionGood d):
    sharpLowerCoeff*Real.sqrt (Real.log ((d:ℝ)+2))≤lacunaryUniversal*Real.sqrt (shellCount d):=by
  have h8:0<Real.log 8:=Real.log_pos (by norm_num)
  have hC:0<lacunaryUniversal:=by unfold lacunaryUniversal;positivity
  have hK:=shellCount_log_lower (Nat.le_trans (by norm_num : 2≤256) hd.1) hd.2.1
  have hD:(256:ℝ)≤d:=by exact_mod_cast hd.1
  have hL:0≤Real.log ((d:ℝ)+2):=Real.log_nonneg (by linarith)
  have H:=Real.sqrt_le_sqrt hK
  rw [Real.sqrt_div hL] at H
  unfold sharpLowerCoeff
  exact (show lacunaryUniversal/Real.sqrt (64*Real.log 8)*Real.sqrt (Real.log ((d:ℝ)+2))=
    lacunaryUniversal*(Real.sqrt (Real.log ((d:ℝ)+2))/Real.sqrt (64*Real.log 8)) from by ring).trans_le (mul_le_mul_of_nonneg_left H hC.le)

theorem shell_large_error_absorb (E:ℝ) (hE:0≤E):
    ∀ᶠ d:ℕ in atTop,ShellDimensionGood d ∧
      0≤lacunaryUniversal*Real.sqrt (shellCount d)-E ∧
      (sharpLowerCoeff/2)*Real.sqrt (Real.log ((d:ℝ)+2))≤lacunaryUniversal*Real.sqrt (shellCount d)-E:=by
  have hC:=sharpLowerCoeff_pos
  have hLog:Tendsto (fun d:ℕ=>Real.log (d:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [shell_dimension_eventually,hLog.eventually_ge_atTop ((2*E/sharpLowerCoeff)^2)] with d hd hL
  have hD0:0<(d:ℝ):=by
    have H:(256:ℝ)≤d:=by exact_mod_cast hd.1
    linarith
  have H:=Real.log_le_log hD0 (by linarith : (d:ℝ)≤(d:ℝ)+2)
  have hZ:2*E/sharpLowerCoeff≤Real.sqrt (Real.log ((d:ℝ)+2)):=
    (Real.le_sqrt (by positivity) ((sq_nonneg _).trans (hL.trans H))).mpr (hL.trans H)
  have hB:2*E≤sharpLowerCoeff*Real.sqrt (Real.log ((d:ℝ)+2)):=
    (div_le_iff₀ hC).mp hZ |>.trans_eq (by ring)
  have hA:=shell_lacunary_sqrt_lower hd
  have hA':0≤lacunaryUniversal*Real.sqrt (shellCount d)-E:=by linarith
  have H':(sharpLowerCoeff/2)*Real.sqrt (Real.log ((d:ℝ)+2))≤lacunaryUniversal*Real.sqrt (shellCount d)-E:=by
    rw [div_mul_eq_mul_div]
    linarith
  exact ⟨hd,hA',H'⟩

end
end R248.Actual
