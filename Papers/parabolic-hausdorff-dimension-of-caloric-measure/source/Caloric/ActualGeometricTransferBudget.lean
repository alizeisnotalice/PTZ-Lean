import Caloric.ActualContractionBudget
import Caloric.ActualKernelInterpolation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact scalar combination following genuine positive-kernel
interpolation. This proves the original geometric budget and may
only be applied after the true L1 / L^(3/2) kernel bounds. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real Finset
set_option maxRecDepth 5000
set_option maxHeartbeats 750000

lemma rpow_interpolate_rewrite {x y a:ℝ} (hx:0<x) (hy:0<y) :
    x^a*y^(1-a)=x*(y/x)^(1-a) := by
  rw [Real.div_rpow hy.le hx.le,←mul_div_assoc]
  have he : x^a*x^(1-a)=x := by rw [←Real.rpow_add hx];simp
  have hpos := Real.rpow_pos_of_pos hx (1-a)
  apply (eq_div_iff hpos.ne').2
  calc
    _=x^a*x^(1-a)*y^(1-a) := by ring
    _=_ := by rw [he]
  -- the preceding identity is used with positive x, y only

lemma actual_interpolation_error_bound {δ a:ℝ} (hδ:0<δ) (ha:0<a) (ha1:a<1)
    {M N:ℕ} (hδLower:(2:ℝ)⁻¹^M≤δ)
    (hb:((M+N:ℕ):ℝ)*(1-a)≤1/100) :
    δ^a*((2:ℝ)^N)^(1-a)≤contractC*δ := by
  have hb0 : 0≤1-a := sub_nonneg.2 ha1.le
  have hRat : (2:ℝ)^N/δ≤(2:ℝ)^(M+N) := by
    have hPow : (2:ℝ)^(M+N)*((2:ℝ)⁻¹^M)=(2:ℝ)^N := by
      rw [pow_add,inv_pow]
      field_simp [pow_ne_zero _ (by norm_num : (2:ℝ)≠0)] <;> ring
    apply (div_le_iff₀ hδ).2
    rw [←hPow]
    exact mul_le_mul_of_nonneg_left hδLower (by positivity)
  rw [rpow_interpolate_rewrite hδ (pow_pos (by norm_num) _)]
  have h1 := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^N/δ) hRat hb0
  have h2 : ((2:ℝ)^(M+N))^(1-a)≤contractC := by
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hb).trans
      actual_rpow_two_small_lt_c.le
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (h1.trans h2) hδ.le

lemma actual_transfer_ratio_bound {M:ℕ} {a:ℝ}
    (ha:0<a) (ha1:a<1) (hM:(5*(M:ℝ))*(1-a)≤1/100) :
    (65537:ℝ)^a*(contractRho M)^(5*a-4)≤contractZ M := by
  let ρ := contractRho M
  have hρ : 0<ρ := by unfold ρ contractRho;positivity
  have hC : (65537:ℝ)^a≤65537 := by
    calc
      _≤(65537:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1.le
      _=_ := Real.rpow_one _
  have he : ρ^(5*a-4)=ρ*(ρ^(-5:ℝ))^(1-a) := by
    calc
      _=ρ^(1+(-5)*(1-a)) := by congr 1;ring
      _=ρ^(1:ℝ)*ρ^((-5)*(1-a)) := Real.rpow_add hρ _ _
      _=_ := by rw [Real.rpow_one,Real.rpow_mul hρ.le]
  have hR : (ρ^(-5:ℝ))^(1-a)≤contractC := by
    have hρEq : ρ=(2:ℝ)^(-(M:ℝ)) := by
      unfold ρ contractRho
      rw [Real.rpow_neg_eq_inv_rpow,Real.rpow_natCast]
    rw [hρEq,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      ←Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      show -(M:ℝ)*(-5)*(1-a)=5*(M:ℝ)*(1-a) by ring]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hM).trans
      actual_rpow_two_small_lt_c.le
  change _≤contractC*65537*ρ
  rw [he]
  calc
    _≤65537*(ρ*contractC) :=
      mul_le_mul hC (mul_le_mul_of_nonneg_left hR hρ.le) (by positivity) (by norm_num)
    _=_ := by ring

lemma actual_correction_term_budget {M:ℕ} {a:ℝ} (ha:0<a) (ha1:a<1)
    (hb:121*(1-a)≤1/100) (hM:(5*(M:ℝ))*(1-a)≤1/100) (d:ℕ) :
    (contractB0*(65537*contractRho M)^d)^a*
      ((2:ℝ)^100*(contractRho M)^(-(4*(d:ℝ))))^(1-a)≤
      contractC*contractB0*(contractZ M)^d := by
  let ρ := contractRho M
  have hρ : 0<ρ := by unfold ρ contractRho;positivity
  have hb0 : 0<contractB0 := by norm_num [contractB0]
  have hBL : (2:ℝ)⁻¹^21≤contractB0 := by norm_num [contractB0]
  have hP : 0<65537*ρ := by positivity
  have hA := actual_interpolation_error_bound (δ:=contractB0) hb0 ha ha1
    (M:=21) (N:=100) hBL (by norm_num;exact hb)
  have hR := actual_transfer_ratio_bound ha ha1 hM
  have h1:((65537*ρ)^d)^a=((65537:ℝ)^a*ρ^a)^d:=by
    rw [←Real.rpow_natCast_mul hP.le d a,mul_comm (d:ℝ) a,Real.rpow_mul_natCast hP.le a d,
      Real.mul_rpow (by norm_num :0≤(65537:ℝ)) hρ.le]
  have h2:(ρ^(-(4*(d:ℝ))))^(1-a)=(ρ^(-4*(1-a)))^d:=by
    rw [←Real.rpow_mul hρ.le,show -(4*(d:ℝ))*(1-a)=(-4*(1-a))*(d:ℝ) by ring,
      Real.rpow_mul_natCast hρ.le]
  have h3:ρ^a*ρ^(-4*(1-a))=ρ^(5*a-4):=by
    rw [←Real.rpow_add hρ]
    congr 1
    ring
  have he :
      (contractB0*(65537*ρ)^d)^a*
        ((2:ℝ)^100*ρ^(-(4*(d:ℝ))))^(1-a)=
      (contractB0^a*((2:ℝ)^100)^(1-a))*((65537:ℝ)^a*ρ^(5*a-4))^d := by
    rw [Real.mul_rpow hb0.le (by positivity),Real.mul_rpow (by positivity) (by positivity),h1,h2]
    calc
      _=(contractB0^a*((2:ℝ)^100)^(1-a))*(((65537:ℝ)^a*ρ^a)^d*(ρ^(-4*(1-a)))^d):=by ring
      _=_:=by
        rw [←mul_pow,show ((65537:ℝ)^a*ρ^a)*ρ^(-4*(1-a))=(65537:ℝ)^a*ρ^(5*a-4) by rw [mul_assoc,h3]]
  change _≤_
  rw [show contractRho M=ρ from rfl,he]
  apply mul_le_mul hA (pow_le_pow_left₀ (by positivity) hR _)
    (pow_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hρ.le _)) _) (by norm_num [contractC,contractB0])

theorem actual_correction_sum_budget {M:ℕ} {a:ℝ} (ha:0<a) (ha1:a<1)
    (hb:121*(1-a)≤1/100) (hM:(5*(M:ℝ))*(1-a)≤1/100)
    (hz:0≤contractZ M) (hz1:contractZ M<1) (N:ℕ) :
    (∑ d ∈ range N,
      (contractB0*(65537*contractRho M)^(d+1))^a*
        ((2:ℝ)^100*(contractRho M)^(-(4*((d+1:ℕ):ℝ))))^(1-a))≤
      contractC^2*contractB0*contractZ M/(1-contractZ M) := by
  have h := sum_le_sum (s:=range N) fun d hd=>actual_correction_term_budget ha ha1 hb hM (d+1)
  calc
    _≤∑ d ∈ range N,contractC*contractB0*(contractZ M)^(d+1) := h
    _≤∑' d:ℕ,contractC*contractB0*(contractZ M)^(d+1) := by
      have hs := ((summable_geometric_of_lt_one hz hz1).mul_left (contractZ M)).mul_left (contractC*contractB0)
      apply (show Summable (fun d:ℕ=>contractC*contractB0*(contractZ M)^(d+1)) by
        simpa [pow_succ,mul_comm,mul_assoc,mul_left_comm] using hs).sum_le_tsum
      intro d hd
      exact mul_nonneg (by norm_num [contractC,contractB0]) (pow_nonneg hz _)
    _=contractC*contractB0*contractZ M/(1-contractZ M) := by
      simp_rw [pow_succ,←mul_assoc]
      rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one hz hz1]
      field_simp [ne_of_gt (sub_pos.2 hz1)] <;> ring
    _≤_ := by
      have hc : 1≤contractC := by norm_num [contractC]
      apply div_le_div_of_nonneg_right _ (by linarith)
      apply mul_le_mul_of_nonneg_right _ hz
      apply mul_le_mul_of_nonneg_right _ (by norm_num [contractB0])
      nlinarith [sq_nonneg (contractC-1)]

/-- Literal total coefficient after the actual physical component bounds.
The hypotheses here are only elementary numeric bounds on the two
source parameters, discharged immediately below. -/
theorem actual_total_transfer_budget {M:ℕ}{θ γ:ℝ}
    (hθ:0<θ)(hθ1:θ<1/2)
    (hδ:(2:ℝ)⁻¹^70<contractB1 M+contractB2 M)
    (hSmall:max (171:ℝ) (5*(M:ℝ))*(1-contractAlpha θ)<1/100)
    (hz:0<contractZ M)(hz1:contractZ M<1)(hSlack:0<contractSlack M θ γ)(N:ℕ):
    (1-contractGain θ*θ/(27*(1+θ)))+
      (contractB1 M+contractB2 M)^(contractAlpha θ)*((2:ℝ)^101)^(1-contractAlpha θ)+
      (∑ d∈Finset.range N,(contractB0*(65537*contractRho M)^(d+1))^(contractAlpha θ)*
      ((2:ℝ)^100*(contractRho M)^(-(4*((d+1:ℕ):ℝ))))^(1-contractAlpha θ))≤
      1-γ := by
  let a:=contractAlpha θ
  have hp:0<1+θ:=by linarith
  have ha:0<a:=by
    unfold a contractAlpha
    apply sub_pos.2
    exact (lt_div_iff₀ hp).2 (by linarith)
  have ha1:a<1:=by
    unfold a contractAlpha
    have h:(3:ℝ)/(1+θ)<3:=(div_lt_iff₀ hp).2 (by linarith)
    linarith
  have hδ0:0<contractB1 M+contractB2 M:=(pow_pos (by norm_num :0<(2:ℝ)⁻¹) 70).trans hδ
  have hS171:171*(1-a)≤1/100:=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 ha1.le)).trans hSmall.le
  have hS121:121*(1-a)≤1/100:=
    (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.2 ha1.le)).trans hS171
  have hS5:5*(M:ℝ)*(1-a)≤1/100:=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 ha1.le)).trans hSmall.le
  have hI:=actual_interpolation_error_bound (δ:=contractB1 M+contractB2 M) hδ0 ha ha1
    (M:=70) (N:=101) hδ.le (by norm_num; exact hS171)
  have hSum:=actual_correction_sum_budget ha ha1 hS121 hS5 hz.le hz1 N
  change (1-contractGain θ*θ/(27*(1+θ)))+
    (contractB1 M+contractB2 M)^a*((2:ℝ)^101)^(1-a)+
    (∑ d∈Finset.range N,(contractB0*(65537*contractRho M)^(d+1))^a*
       ((2:ℝ)^100*(contractRho M)^(-(4*((d+1:ℕ):ℝ))))^(1-a))≤1-γ
  apply (add_le_add (add_le_add le_rfl hI) hSum).trans
  unfold contractSlack at hSlack
  linarith only [hSlack]

lemma actual_fixed_parameter_interpolation :
    0<contractAlpha fixedTheta ∧ contractAlpha fixedTheta<1 ∧
    1/(1+fixedTheta)=contractAlpha fixedTheta+(1-contractAlpha fixedTheta)/(3/2) := by
  norm_num [contractAlpha,fixedTheta]

lemma actual_allpole_parameter_interpolation :
    0<contractAlpha allPoleTheta ∧ contractAlpha allPoleTheta<1 ∧
    1/(1+allPoleTheta)=contractAlpha allPoleTheta+(1-contractAlpha allPoleTheta)/(3/2) := by
  norm_num [contractAlpha,allPoleTheta]

/-- Source row I, with every finite number of earlier corrections,
and exact published constants. -/
theorem actual_fixed_row_transfer_budget (N:ℕ):
    (1-contractGain fixedTheta*fixedTheta/(27*(1+fixedTheta)))+
      (contractB1 43+contractB2 43)^(contractAlpha fixedTheta)*((2:ℝ)^101)^(1-contractAlpha fixedTheta)+
      (∑ d∈Finset.range N,(contractB0*(65537*contractRho 43)^(d+1))^(contractAlpha fixedTheta)*
      ((2:ℝ)^100*(contractRho 43)^(-(4*((d+1:ℕ):ℝ))))^(1-contractAlpha fixedTheta))≤
      1-fixedGamma :=
  actual_total_transfer_budget (by norm_num [fixedTheta]) (by norm_num [fixedTheta])
    actual_contraction_aux_scalars.1 actual_contraction_aux_scalars.2.2.2.1
    actual_contraction_aux_scalars.2.2.2.2.2.1 actual_contraction_aux_scalars.2.2.2.2.2.2.1
    (((by norm_num):0<2/(10:ℝ)^16).trans actual_contraction_row1_rational) N

/-- Source row II, with every finite number of earlier corrections. -/
theorem actual_allpole_row_transfer_budget (N:ℕ):
    (1-contractGain allPoleTheta*allPoleTheta/(27*(1+allPoleTheta)))+
      (contractB1 66+contractB2 66)^(contractAlpha allPoleTheta)*((2:ℝ)^101)^(1-contractAlpha allPoleTheta)+
      (∑ d∈Finset.range N,(contractB0*(65537*contractRho 66)^(d+1))^(contractAlpha allPoleTheta)*
      ((2:ℝ)^100*(contractRho 66)^(-(4*((d+1:ℕ):ℝ))))^(1-contractAlpha allPoleTheta))≤
      1-allPoleGamma :=
  actual_total_transfer_budget (by norm_num [allPoleTheta]) (by norm_num [allPoleTheta])
    actual_contraction_aux_scalars.2.1 actual_contraction_aux_scalars.2.2.2.2.1
    actual_contraction_aux_scalars.2.2.2.2.2.2.2.1 actual_contraction_aux_scalars.2.2.2.2.2.2.2.2
    (((by norm_num):0<2/(10:ℝ)^9).trans actual_contraction_row2_rational) N

end Caloric.Actual
