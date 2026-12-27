import Caloric.ActualJWContourOuterUnit
/-! Uniform scalar gradient cap for the two actual local level-curve
constructions. In the boundary branch the derivative bound is
2·3^64 m/r; in the nonboundary branch it is m/(α-r)+4M'S.
The small Type-II ratio necessarily selects the boundary branch.
No contour theorem is claimed in this scalar module. Source-only. -/
noncomputable section
open scoped Classical BigOperators ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory Real Filter
open JWGridSquare

def jwBoundaryGradientFactor:ℝ:=2*(3:ℝ)^64

def jwAllGradientFactor:ℝ:=max 1 (max ((2*jwContourConstant+4)*18)
    (jwBoundaryGradientFactor*(2*jwContourConstant)*18))

theorem jwBoundaryGradientFactor_nonneg:0≤jwBoundaryGradientFactor:=by
  unfold jwBoundaryGradientFactor;positivity

theorem jwAllGradientFactor_ge_one:1≤jwAllGradientFactor:=le_max_left _ _

theorem jw_nonboundary_gradient_cap {m ℓ r M:ℝ}(hm:0<m)(hℓ:0<ℓ)(hr:0<r)
    (hM:1≤M)(N:ℕ)(hN:0<N)(hmℓ:m≤18*M*ℓ)
    (hBranch:2*r≤m/(jwContourConstant*(18*M)*(N:ℝ))):
    m/(m/(jwContourConstant*(18*M)*(N:ℝ))-r)+4*(18*M)*(N:ℝ)≤
      jwAllGradientFactor*M*(N:ℝ):=by
  have hM':0<18*M:=by linarith
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  have H:=jw_contour_scalar_selection hm hℓ hr hM' N hN hmℓ
  have hB:=H.2.2.2.2.2.1 hBranch
  have hC:(2*jwContourConstant+4)*18≤jwAllGradientFactor:=
    (le_max_left _ _).trans (le_max_right _ _)
  calc
    _≤(2*jwContourConstant+4)*(18*M)*(N:ℝ):=hB
    _=((2*jwContourConstant+4)*18)*M*(N:ℝ):=by ring
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by linarith)) hNr.le

theorem jw_boundary_gradient_cap {m ℓ r M:ℝ}(hm:0<m)(hℓ:0<ℓ)(hr:0<r)
    (hM:1≤M)(N:ℕ)(hN:0<N)(hmℓ:m≤18*M*ℓ)
    (hBranch:m/(jwContourConstant*(18*M)*(N:ℝ))<2*r):
    jwBoundaryGradientFactor*(m/r)≤jwAllGradientFactor*M*(N:ℝ):=by
  have hM':0<18*M:=by linarith
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  have H:=jw_contour_scalar_selection hm hℓ hr hM' N hN hmℓ
  have hB:=H.2.2.2.2.2.2 hBranch
  have hC:jwBoundaryGradientFactor*(2*jwContourConstant)*18≤jwAllGradientFactor:=
    (le_max_right _ _).trans (le_max_right _ _)
  calc
    _≤jwBoundaryGradientFactor*(2*jwContourConstant*(18*M)*(N:ℝ)):=
      mul_le_mul_of_nonneg_left hB jwBoundaryGradientFactor_nonneg
    _=(jwBoundaryGradientFactor*(2*jwContourConstant)*18)*M*(N:ℝ):=by ring
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by linarith)) hNr.le

theorem jw_typeII_gradient_cap {m r M ρ δ:ℝ}(hm:0<m)(hr:0<r)(hM:1≤M)
    (N:ℕ)(hN:0<N)(hρ:0<ρ)(hρ1:ρ≤1)(hδ:0<δ)(hType:m≤r*ρ^δ):
    m/(jwContourConstant*(18*M)*(N:ℝ))<2*r∧
      jwBoundaryGradientFactor*(m/r)≤jwBoundaryGradientFactor*ρ^δ:=by
  obtain ⟨hB,hRatio⟩:=jw_typeII_boundary_selected hm hr (show 1≤18*M by linarith)
    N hN hρ hρ1 hδ hType
  exact ⟨hB,mul_le_mul_of_nonneg_left hRatio jwBoundaryGradientFactor_nonneg⟩

theorem jw_allGradient_log_cap {N:ℕ}(hN:0<N){M:ℝ}(hM:1≤M)
    {B:ℝ}(hB:0<B)(hBound:B≤jwAllGradientFactor*M*((N+2:ℕ):ℝ)):
    max 0 (Real.log B)≤Real.log ((max 1 (3*jwAllGradientFactor/Real.log 2))*
      M^2*Real.log (1/(1/2:ℝ)^N)):=by
  let C:=max 1 (3*jwAllGradientFactor/Real.log 2)
  have hN1:1≤(N:ℝ):=by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN.ne')
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hC:1≤C:=le_max_left _ _
  have hC2:3*jwAllGradientFactor≤C*Real.log 2:=
    (div_le_iff₀ hlog).mp (le_max_right _ _)
  have hQ:Real.log (1/(1/2:ℝ)^N)=(N:ℝ)*Real.log 2:=by
    rw [one_div,Real.log_inv,Real.log_pow,show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,Real.log_inv]
    ring
  have hF:0≤jwAllGradientFactor:=le_trans (by norm_num) jwAllGradientFactor_ge_one
  have hC3:1≤C*M^2*Real.log (1/(1/2:ℝ)^N):=by
    rw [hQ]
    have hSM:1≤M^2:=one_le_pow₀ hM
    have hSN:1≤M^2*(N:ℝ):=one_le_mul_of_one_le_of_one_le hSM hN1
    calc
      1≤3*jwAllGradientFactor:=by linarith [jwAllGradientFactor_ge_one]
      _≤C*Real.log 2:=hC2
      _=C*Real.log 2*1:=by ring
      _≤C*Real.log 2*(M^2*(N:ℝ)):=
        mul_le_mul_of_nonneg_left hSN (mul_nonneg (by linarith) hlog.le)
      _=C*M^2*((N:ℝ)*Real.log 2):=by ring
  have hBranchB:B≤C*M^2*Real.log (1/(1/2:ℝ)^N):=by
    rw [hQ]
    have hN2:((N+2:ℕ):ℝ)≤3*(N:ℝ):=by push_cast;linarith
    have hMtwo:M≤M^2:=by
      calc
        M=M*1:=by ring
        _≤M*M:=mul_le_mul_of_nonneg_left hM (by linarith)
        _=M^2:=by ring
    have hM3:M*(N:ℝ)≤M^2*(N:ℝ):=
      mul_le_mul_of_nonneg_right hMtwo (by positivity)
    calc
      B≤jwAllGradientFactor*M*((N+2:ℕ):ℝ):=hBound
      _≤jwAllGradientFactor*M*(3*(N:ℝ)):=
        mul_le_mul_of_nonneg_left hN2 (mul_nonneg hF (by linarith))
      _=(3*jwAllGradientFactor)*(M*(N:ℝ)):=by ring
      _≤(C*Real.log 2)*(M*(N:ℝ)):=
        mul_le_mul_of_nonneg_right hC2 (by positivity)
      _≤(C*Real.log 2)*(M^2*(N:ℝ)):=
        mul_le_mul_of_nonneg_left hM3 (mul_nonneg (by linarith) hlog.le)
      _=C*M^2*((N:ℝ)*Real.log 2):=by ring
  apply max_le
  · exact Real.log_nonneg hC3
  · exact Real.log_le_log hB hBranchB

#print axioms jw_nonboundary_gradient_cap
#print axioms jw_boundary_gradient_cap
#print axioms jw_typeII_gradient_cap
#print axioms jw_allGradient_log_cap
end Caloric.Actual
