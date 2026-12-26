import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic
namespace R157
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

def coronaPhiBound0 (M K:ℝ):ℝ:=M*K
def coronaPhiBound1 (M K:ℝ):ℝ:=K+M^2*K^2
def coronaPhiBound2 (M K:ℝ):ℝ:=2*M*K^2+2*M^3*K^3

/-- Uniform pointwise bounds for the exact algebraic Wirtinger
formulas for φ=conj f/(∑|f|²). t is the reciprocal real denominator;
no estimate for f'' is required. -/
theorem corona_actual_phi_budget (M K W:ℝ)(hM:0 ≤ M)(hK:0 ≤ K)(hW:0 ≤ W)
    (a a' t Dz Db Dzb:ℂ)
    (ha:‖a‖ ≤ M)(ha':‖a'‖ ≤ W)(ht:‖t‖ ≤ K)
    (hz:‖Dz‖ ≤ M*W)(hb:‖Db‖ ≤ M*W)(hzb:‖Dzb‖ ≤ W^2):
    ‖conj a*t‖ ≤ coronaPhiBound0 M K ∧ 
    ‖-conj a*t^2*Dz‖ ≤ coronaPhiBound1 M K*W ∧ 
    ‖conj a'*t-conj a*t^2*Db‖ ≤ coronaPhiBound1 M K*W ∧ 
    ‖-conj a'*t^2*Dz-conj a*t^2*Dzb+2*conj a*t^3*Db*Dz‖ ≤ coronaPhiBound2 M K*W^2:=by
  have hK2:‖t‖^2 ≤ K^2:=pow_le_pow_left₀ (norm_nonneg _) ht _
  have hK3:‖t‖^3 ≤ K^3:=pow_le_pow_left₀ (norm_nonneg _) ht _
  have h0:‖conj a*t‖ ≤ M*K:=by
    rw [norm_mul,Complex.norm_conj]
    gcongr
  have hT:∀v:ℂ,‖v‖ ≤ M*W→‖conj a*t^2*v‖ ≤ M*K^2*(M*W):=by
    intro v hv
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_conj]
    gcongr
  have hZ:‖-conj a*t^2*Dz‖ ≤ M*K^2*(M*W):=by
    simpa [norm_mul,norm_neg,norm_pow] using hT Dz hz
  have hFirst:‖conj a'*t‖ ≤ W*K:=by
    rw [norm_mul,Complex.norm_conj];gcongr
  have hB:‖conj a'*t-conj a*t^2*Db‖ ≤ W*K+M*K^2*(M*W):=
    (norm_sub_le _ _).trans (add_le_add hFirst (hT Db hb))
  have hB1:‖-conj a'*t^2*Dz‖ ≤ W*K^2*(M*W):=by
    rw [norm_mul,norm_mul,norm_neg,norm_pow,Complex.norm_conj]
    gcongr
  have hB2:‖conj a*t^2*Dzb‖ ≤ M*K^2*W^2:=by
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_conj]
    gcongr
  have hB3:‖2*conj a*t^3*Db*Dz‖ ≤ 2*M*K^3*(M*W)*(M*W):=by
    simp only [norm_mul,norm_pow,Complex.norm_conj,norm_ofNat]
    gcongr
  have hMix:‖-conj a'*t^2*Dz-conj a*t^2*Dzb+2*conj a*t^3*Db*Dz‖ ≤ 
      W*K^2*(M*W)+M*K^2*W^2+2*M*K^3*(M*W)*(M*W):=
    (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hB1 hB2)) hB3)
  refine ⟨h0,?_ ,?_ ,?_⟩
  · refine hZ.trans ?_
    unfold coronaPhiBound1
    nlinarith [mul_nonneg hK hW]
  · convert hB using 1
    unfold coronaPhiBound1
    ring
  · convert hMix using 1
    unfold coronaPhiBound2
    ring

def coronaUbound0 (M K:ℝ):ℝ:=2*coronaPhiBound0 M K*coronaPhiBound1 M K
def coronaUbound1 (M K:ℝ):ℝ:=2*((coronaPhiBound1 M K)^2+coronaPhiBound0 M K*coronaPhiBound2 M K)

/-- Literal skew kernel and its z derivative bound. Every input
corresponds to a true pointwise derivative of the scalar φ row,
and the output uses only the first derivatives of the original row. -/
theorem corona_actual_skew_budget (C0 C1 C2 W:ℝ)
    (h0:0 ≤ C0)(h1:0 ≤ C1)(h2:0 ≤ C2)(hW:0 ≤ W)
    (φ₁ φ₂ z₁ z₂ b₁ b₂ zb₁ zb₂ h h':ℂ)
    (hφ₁:‖φ₁‖ ≤ C0)(hφ₂:‖φ₂‖ ≤ C0)
    (hz₁:‖z₁‖ ≤ C1*W)(hz₂:‖z₂‖ ≤ C1*W)
    (hb₁:‖b₁‖ ≤ C1*W)(hb₂:‖b₂‖ ≤ C1*W)
    (hzb₁:‖zb₁‖ ≤ C2*W^2)(hzb₂:‖zb₂‖ ≤ C2*W^2):
    ‖(φ₁*b₂-φ₂*b₁)*h‖ ≤ 2*C0*C1*W*‖h‖ ∧ 
    ‖(z₁*b₂+φ₁*zb₂-z₂*b₁-φ₂*zb₁)*h+(φ₁*b₂-φ₂*b₁)*h'‖ ≤ 
      2*(C1^2+C0*C2)*W^2*‖h‖+2*C0*C1*W*‖h'‖:=by
  have hA:‖φ₁*b₂-φ₂*b₁‖ ≤ 2*C0*C1*W:=by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    calc
      _ ≤ C0*(C1*W)+C0*(C1*W):=by gcongr
      _=_:=by ring
  have hB:‖z₁*b₂+φ₁*zb₂-z₂*b₁-φ₂*zb₁‖ ≤ 2*(C1^2+C0*C2)*W^2:=by
    calc
      _ ≤ ‖z₁*b₂+φ₁*zb₂-z₂*b₁‖+‖φ₂*zb₁‖:=norm_sub_le _ _
      _ ≤ (‖z₁*b₂+φ₁*zb₂‖+‖z₂*b₁‖)+‖φ₂*zb₁‖:=
        by gcongr; exact norm_sub_le _ _
      _ ≤ ((‖z₁*b₂‖+‖φ₁*zb₂‖)+‖z₂*b₁‖)+‖φ₂*zb₁‖:=
        by gcongr; exact norm_add_le _ _
      _ ≤ (C1*W)*(C1*W)+C0*(C2*W^2)+(C1*W)*(C1*W)+C0*(C2*W^2):=by
        simp only [norm_mul]
        gcongr
      _=_:=by ring
  constructor
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
end
end R157
