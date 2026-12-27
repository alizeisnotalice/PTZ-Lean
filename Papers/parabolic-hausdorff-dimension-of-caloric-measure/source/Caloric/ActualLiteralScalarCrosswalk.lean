import Caloric.ActualLiteralPhysicalStage
import Caloric.ActualListSourceScale
import Caloric.ActualGeometricTransferBudget

/-! Exact scalar source rows from physical scale coefficients,
with the real correction sum reindexed by d=n-i. This is a
coefficient crosswalk only; it invokes the actual stage proof.
Source-only until the primary scalar budget and these wrappers
are compiled. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Finset
set_option maxHeartbeats 2000000

theorem actual_source_clock_inverse_sqrt {M:ℕ}(hM:1≤M):
    √(((2*sourceListK M:ℕ):ℝ)⁻¹)=contractRho M:=by
  have h:=sourceListL_exact hM 1
  have he: √(((2*sourceListK M:ℕ):ℝ))=(contractRho M)⁻¹:=by
    change √(((2*sourceListK M:ℕ):ℝ)^1)=((contractRho M)⁻¹)^1 at h
    simp only [pow_one] at h
    exact h
  rw [Real.sqrt_inv,he,inv_inv]

def actualSourceCorrectionTerm (M:ℕ)(u:ℝ)(j:ℕ):ℝ:=
  (contractB0*(65537*contractRho M)^j)^u*
    ((2:ℝ)^100*(contractRho M)^(-(4*(j:ℝ))))^(1-u)

theorem actualSourceCorrectionTerm_nonneg (M:ℕ)(u:ℝ)(j:ℕ):
    0≤actualSourceCorrectionTerm M u j:=by
  unfold actualSourceCorrectionTerm contractB0 contractRho
  positivity

theorem actual_literal_correction_coeff_eq {M:ℕ}(hM:1≤M)(n i:ℕ){u:ℝ}
    (hu:0≤u)(hu1:u≤1):
    literalPhysicalCorrectionCoefficient (2*sourceListK M) n i u=
      ENNReal.ofReal (actualSourceCorrectionTerm M u (n-i)):=by
  unfold literalPhysicalCorrectionCoefficient actualSourceCorrectionTerm
  rw [actual_source_clock_inverse_sqrt hM,sourceListL_exact hM]
  have hρ:0<contractRho M:=by unfold contractRho;positivity
  have he:((contractRho M)⁻¹^(n-i))^4=(contractRho M)^(-(4*((n-i:ℕ):ℝ))):=by
    rw [←pow_mul,inv_pow,Real.rpow_neg hρ.le]
    congr 1
    rw [←Real.rpow_natCast]
    push_cast
    congr 1
    ring
  rw [he,show (3/(27*65537):ℝ)=contractB0 from rfl]
  have h1:0≤contractB0*(65537*contractRho M)^(n-i):=by unfold contractB0;positivity
  have h2:0≤(2:ℝ)^100*(contractRho M)^(-(4*((n-i:ℕ):ℝ))):=by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg h1 hu,ENNReal.ofReal_rpow_of_nonneg h2 (sub_nonneg.2 hu1)]
  exact (ENNReal.ofReal_mul (Real.rpow_nonneg h1 _)).symm

theorem actual_literal_correction_sum_eq {M:ℕ}(hM:1≤M)(n:ℕ){u:ℝ}(hu:0≤u)(hu1:u≤1):
    (∑i:Fin n,literalPhysicalCorrectionCoefficient (2*sourceListK M) n i.val u)=
      ENNReal.ofReal (∑j∈Finset.range n,actualSourceCorrectionTerm M u (j+1)):=by
  simp_rw [actual_literal_correction_coeff_eq hM n _ hu hu1]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>actualSourceCorrectionTerm_nonneg M u _)]
  congr 1
  let F:Fin n→ℝ:=fun i=>actualSourceCorrectionTerm M u (i.val+1)
  have h:=Equiv.sum_comp (Fin.revPerm (n:=n)) F
  have he:∀i:Fin n,F (Fin.revPerm i)=actualSourceCorrectionTerm M u (n-i.val):=by
    intro i
    unfold F
    congr 1
    change n-(i.val+1)+1=n-i.val
    have hi:=i.isLt
    omega
  simp_rw [he] at h
  rw [h]
  exact Fin.sum_univ_eq_sum_range (fun j=>actualSourceCorrectionTerm M u (j+1)) n

theorem actual_literal_scalar_budget {M:ℕ}(hM:1≤M){θ γ:ℝ}{b:ℝ}(hb:0≤b)
    {u:ℝ}(hu:0≤u)(hu1:u≤1)(hθ:0≤θ)(hθ1:θ≤1/4)
    (n:ℕ)
    (hBudget:literalPairFactor θ+b^u*((2:ℝ)^101)^(1-u)+
      ∑j∈Finset.range n,actualSourceCorrectionTerm M u (j+1)≤1-γ):
    ENNReal.ofReal (literalPairFactor θ)+(ENNReal.ofReal b)^u*(ENNReal.ofReal ((2:ℝ)^101))^(1-u)+
      (∑i:Fin n,literalPhysicalCorrectionCoefficient (2*sourceListK M) n i.val u)≤ENNReal.ofReal (1-γ):=by
  have hA:0≤literalPairFactor θ:=(Real.rpow_nonneg (literalPairMoment_nonneg hθ hθ1) _).trans
    (literalPairFactor_root hθ hθ1)
  have hB:0≤b^u*((2:ℝ)^101)^(1-u):=by positivity
  rw [actual_literal_correction_sum_eq hM n hu hu1,
    ENNReal.ofReal_rpow_of_nonneg hb hu,ENNReal.ofReal_rpow_of_nonneg (by positivity :0≤(2:ℝ)^101) (sub_nonneg.2 hu1),
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hb _),←ENNReal.ofReal_add hA hB,
    ←ENNReal.ofReal_add (add_nonneg hA hB) (Finset.sum_nonneg (fun i _=>actualSourceCorrectionTerm_nonneg M u _))]
  exact ENNReal.ofReal_le_ofReal hBudget

end Caloric.Actual
