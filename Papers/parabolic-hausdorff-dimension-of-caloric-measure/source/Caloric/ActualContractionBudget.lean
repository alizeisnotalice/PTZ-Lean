import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Draft exact rational appendix arithmetic for the two actual
parameter rows. These scalar checks do not prove either contraction
unless the preceding physical operator inequalities are proved. -/
noncomputable section
namespace Caloric.Actual
open Real

def contractB : ℝ := (2:ℝ)⁻¹^18
def contractRho (M : ℕ) : ℝ := (2:ℝ)⁻¹^M
def contractXi (M : ℕ) : ℝ := contractB*contractRho M/(1-contractRho M)
def contractG (M : ℕ) : ℝ := contractB/contractRho M-1
def contractB1 (M : ℕ) : ℝ := 2/(27*contractG M)
def contractB2 (M : ℕ) : ℝ := 2048*contractXi M/26*(2+1/contractB)
def contractB0 : ℝ := 3/(27*65537)
def contractC : ℝ := 101/100
def contractZ (M : ℕ) : ℝ := contractC*65537*contractRho M
def contractGain (θ : ℝ) : ℝ := 205/1000-θ/2*(1024+6*27)
def contractAlpha (θ : ℝ) : ℝ := 3/(1+θ)-2
def contractSlack (M : ℕ) (θ γ : ℝ) : ℝ :=
  contractGain θ*θ/(27*(1+θ))-contractC*(contractB1 M+contractB2 M)-
    contractC^2*contractB0*contractZ M/(1-contractZ M)-γ

def fixedTheta : ℝ := 5/2^19
def fixedGamma : ℝ := 68171701/10^15
def allPoleTheta : ℝ := (2:ℝ)⁻¹^21
def allPoleGamma : ℝ := allPoleTheta/560

theorem actual_contraction_row1_rational :
    2/(10:ℝ)^16<contractSlack 43 fixedTheta fixedGamma := by
  norm_num [contractSlack,contractB,contractRho,contractXi,contractG,contractB1,
    contractB2,contractB0,contractC,contractZ,contractGain,fixedTheta,fixedGamma]

theorem actual_contraction_row2_rational :
    2/(10:ℝ)^9<contractSlack 66 allPoleTheta allPoleGamma := by
  norm_num [contractSlack,contractB,contractRho,contractXi,contractG,contractB1,
    contractB2,contractB0,contractC,contractZ,contractGain,allPoleTheta,allPoleGamma]

theorem actual_contraction_row1_dimension_slack :
    3/(10:ℝ)^8<4170*fixedGamma-43*fixedTheta*(693147181/10^9) := by
  norm_num [fixedGamma,fixedTheta]

theorem actual_contraction_row2_dimension_slack :
    3/(10:ℝ)^7<26000*allPoleGamma-66*allPoleTheta*(693147181/10^9) := by
  norm_num [allPoleGamma,allPoleTheta]

theorem actual_contraction_aux_scalars :
    (2:ℝ)⁻¹^70<contractB1 43+contractB2 43 ∧
    (2:ℝ)⁻¹^70<contractB1 66+contractB2 66 ∧
    (2:ℝ)⁻¹^21<contractB0 ∧
    max (171:ℝ) (5*43)*(1-contractAlpha fixedTheta)<1/100 ∧
    max (171:ℝ) (5*66)*(1-contractAlpha allPoleTheta)<1/100 ∧
    0<contractZ 43 ∧ contractZ 43<1 ∧
    0<contractZ 66 ∧ contractZ 66<1 := by
  norm_num [contractB,contractRho,contractXi,contractG,contractB1,contractB2,
    contractB0,contractC,contractZ,contractAlpha,fixedTheta,allPoleTheta]

theorem actual_rpow_two_small_lt_c : (2:ℝ)^(1/100:ℝ)<contractC := by
  unfold contractC
  have h := Real.log_le_sub_one_of_pos (show 0<((101/100:ℝ)⁻¹) by norm_num)
  rw [Real.log_inv] at h
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),←Real.exp_log (show 0<(101/100:ℝ) by norm_num)]
  apply Real.exp_lt_exp.mpr
  norm_num at h
  linarith [Real.log_two_lt_d9]

theorem actual_fixed_pole_excess_exact :
    (1:ℝ)/4170 < -log (1-fixedGamma)/(43*fixedTheta*log 2) := by
  have hLog := Real.log_two_lt_d9
  have hPos : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hSmall : 0<fixedGamma ∧ fixedGamma<1 := by norm_num [fixedGamma]
  have hTheta : 0<fixedTheta := by norm_num [fixedTheta]
  have hB := Real.log_lt_sub_one_of_pos (show 0<1-fixedGamma by linarith [hSmall.2])
    (show 1-fixedGamma≠1 by linarith [hSmall.1])
  apply (lt_div_iff₀ (mul_pos (mul_pos (by norm_num) hTheta) hPos)).2
  norm_num [fixedGamma,fixedTheta] at hB ⊢
  linarith

theorem actual_all_pole_excess_exact :
    (1:ℝ)/26000 < -log (1-allPoleGamma)/(66*allPoleTheta*log 2) := by
  have hLog := Real.log_two_lt_d9
  have hPos : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hSmall : 0<allPoleGamma ∧ allPoleGamma<1 := by norm_num [allPoleGamma,allPoleTheta]
  have hTheta : 0<allPoleTheta := by norm_num [allPoleTheta]
  have hB := Real.log_lt_sub_one_of_pos (show 0<1-allPoleGamma by linarith [hSmall.2])
    (show 1-allPoleGamma≠1 by linarith [hSmall.1])
  apply (lt_div_iff₀ (mul_pos (mul_pos (by norm_num) hTheta) hPos)).2
  norm_num [allPoleGamma,allPoleTheta] at hB ⊢
  linarith

end Caloric.Actual
