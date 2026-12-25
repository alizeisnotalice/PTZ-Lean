import R248.ActualCubeShellAverage
import R248.ActualShellResponse
import R248.ActualShellLargeDimension

/-! Large-dimensional actual cube lower. The pointwise response and
the shell Fourier/convolution bridge are kernel-proved, not assumptions. -/
namespace R248.Actual
open Real MeasureTheory Set Filter Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def cubeLowerCoeff:ℝ:=(5/16:ℝ)*(sharpLowerCoeff/2)

theorem cubeLowerCoeff_pos:0<cubeLowerCoeff:=by
  unfold cubeLowerCoeff
  exact mul_pos (by norm_num) (div_pos sharpLowerCoeff_pos (by norm_num))

theorem cube_full_scalar_large_lower {n:ℕ}
    (hd:ShellDimensionGood (n+1))
    (hRoom:0≤lacunaryUniversal*Real.sqrt (shellCount (n+1))-2309)
    (hAbsorb:(sharpLowerCoeff/2)*Real.sqrt (Real.log (((n+1:ℕ):ℝ)+2))
      ≤lacunaryUniversal*Real.sqrt (shellCount (n+1))-2309) (p:OscExponent):
    ENNReal.ofReal (cubeLowerCoeff*Real.sqrt (Real.log (((n+1:ℕ):ℝ)+2)))≤
      fullRieszNorm (d:=n+1) (by omega) .cube p 0:=by
  let d:=n+1
  let K:=shellCount d
  let L:=shellFrequencyCap d
  let j:Fin d:=⟨1,by have H:=hd.1;omega⟩
  have hij:(0:Fin d)≠j:=by
    intro h
    have H:=congrArg Fin.val h
    change 0=1 at H
    omega
  obtain ⟨hL,hLd,hMargin,hDim,hsep⟩:=shell_dimension_parameters hd
  have hD:256≤d:=hd.1
  have hFreq:∀ k∈range K,shellFrequency .cube k≤L:=fun k hk=>
    shellCount_frequency (by omega :2≤d) hd.2.2.1 .cube hk
  have hm:∀ k∈range K,8/Real.sqrt (d:ℝ)≤1/(4000*(shellFrequency .cube k)^2):=by
    intro k hk
    apply hMargin.trans
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos .cube k)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos .cube k).le (hFreq k hk) 2) (by norm_num))
  have hDim':∀ k∈range K,1/(d:ℝ)≤1/(2000*(shellFrequency .cube k)^2):=by
    intro k hk
    apply hDim.trans
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos (shellFrequency_pos .cube k)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shellFrequency_pos .cube k).le (hFreq k hk) 2) (by norm_num))
  let a:=fun k s=>shellCoeff (shellFrequency .cube k) s 0 j
  have hCoeff:∀ s:ℝ,|s-1| ≤ 8/Real.sqrt (d:ℝ)→ ∀ k∈range K,(1/2000:ℝ)≤a k s ∧ a k s≤3/10:=by
    intro s hs k hk
    exact shellCoeff_bounds hD (shellFrequency_ge_one .cube k) (hm k hk) (hDim' k hk)
      ((shellWindow_mem_iff d s).mpr hs) hij
  have hLip:∀ s t:ℝ,|s-1| ≤ 8/Real.sqrt (d:ℝ)→ |t-1| ≤ 8/Real.sqrt (d:ℝ)→
    ∀ k∈range K,|a k s-a k t| ≤ 100*(1+Real.sqrt (d:ℝ)*shellFrequency .cube k)*|s-t| :=by
    intro s t hs ht k hk
    exact shellCoeff_lipschitz hD (shellFrequency_ge_one .cube k) (hm k hk) (hDim' k hk)
      ((shellWindow_mem_iff d s).mpr hs) ((shellWindow_mem_iff d t).mpr ht) hij
  let r₀:=Real.sqrt ((d:ℝ)/3)
  have hr:0<r₀:=by unfold r₀;positivity
  let f:=shellInput (n:=n) .cube K hr
  have hApprox:=cubeShell_frozen_approx hD K hL hLd hFreq hsep a
    (by norm_num :0<(1/2000:ℝ)) (by norm_num :0<(3/10:ℝ)) (by norm_num :0≤(100:ℝ)) (by norm_num :0≤(300:ℝ))
    hCoeff hLip (fun s u _ hs hv=>actual_shell_uniform_response hD .cube K hr
      ((shellWindow_mem_iff d s).mpr hs) hL hLd hFreq hMargin hDim u j hij hv)
  dsimp only at hApprox
  rw [show (300:ℝ)+30*(3/10:ℝ)+20*100=2309 by norm_num] at hApprox
  have hC:∀ v∈transverseGood n,∀ k∈range K,(1/2000:ℝ)≤a k (Real.sqrt (transverseSquare v)) ∧
    a k (Real.sqrt (transverseSquare v))≤3/10:=by
    intro v hv k hk
    apply hCoeff _ _ k hk
    exact (transverseGood_sqrt_deviation hv).le.trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  have H:=cube_actual_lacunary_receiver hD f (shellInput_bounded .cube K hr) (shellInput_support .cube K hr)
    K (fun v k=>a k (Real.sqrt (transverseSquare v))) (by norm_num :0<(1/2000:ℝ))
    (by norm_num :0<(3/10:ℝ)) (by norm_num :0≤(2309:ℝ)) hC hRoom hApprox p
  refine (ENNReal.ofReal_le_ofReal ?_).trans H
  unfold cubeLowerCoeff
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hAbsorb (by norm_num)

end
end R248.Actual
