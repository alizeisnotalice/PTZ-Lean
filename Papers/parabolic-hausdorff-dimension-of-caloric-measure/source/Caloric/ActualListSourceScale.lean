import Caloric.ActualListLemmaSeven
import Caloric.ActualContractionBudget

/-! Exact original dyadic scale normalization, not an arbitrary
geometric ratio. This discharges the parameters M=43 and M=66 and
all larger admissible M used by the published source. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

def sourceListK (M:ℕ):ℕ:=2^(2*M-1)

lemma sourceListK_ge16 {M:ℕ}(hM:19≤M):16≤sourceListK M := by
  unfold sourceListK
  calc
    16=2^4:=by norm_num
    _≤2^(2*M-1):=Nat.pow_le_pow_right (by norm_num) (by omega)

lemma sourceListB_eq {M:ℕ}(hM:1≤M):2*sourceListK M=2^(2*M) := by
  unfold sourceListK
  calc
    _=2^(2*M-1+1):=by rw [pow_succ];ring
    _=_:=by congr 1;omega

lemma sourceListRho_bounds {M:ℕ}(hM:19≤M):
    0<contractRho M∧contractRho M≤(1/2:ℝ)^8∧2*contractRho M≤(1/2:ℝ)^18 := by
  unfold contractRho
  have h:=pow_le_pow_of_le_one (by norm_num :0≤(2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹≤1) hM
  refine ⟨by positivity,?_ ,?_⟩
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 8≤M by omega)).trans_eq (by norm_num)
  · exact (mul_le_mul_of_nonneg_left h (by norm_num :0≤(2:ℝ))).trans_eq (by norm_num)

lemma sourceListL_exact {M:ℕ}(hM:1≤M)(n:ℕ):
    √(normalizedListScale (2*sourceListK M) (n+1):ℝ)=(contractRho M)⁻¹^n := by
  unfold normalizedListScale contractRho
  change √(((2*sourceListK M:ℕ):ℝ)^((n+1)-1))=(((2:ℝ)⁻¹^M)⁻¹)^n
  rw [sourceListB_eq hM]
  push_cast
  have he:((2:ℝ)^(2*M))^n=(((2:ℝ)^M)^n)^2 := by
    simp only [←pow_mul]
    congr 1;ring
  rw [he,sqrt_sq (by positivity),inv_pow (2:ℝ) M,inv_inv]

theorem actual_list_lemma_7_source_scale {M n k:ℕ}(hM:19≤M)(hk:0<k)
    (κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:ListInput n k,∀ᵐx∂κ i,x∈actualSpatialGroup (contractRho M) i.2.2)
    {f:ListInput n k→ℝ≥0∞}(hf:Measurable f):
    ∃g:ListOutput n k→ℝ≥0∞,Measurable g ∧
      Measure.map Prod.fst ((actualListJointTransport (2*sourceListK M) (contractRho M) κ).withDensity (f∘Prod.snd))=
        (listOutputReference n k).withDensity g ∧
      listLqNorm (listOutputReference n k) g≤
        ENNReal.ofReal (2^100*((contractRho M)⁻¹^n)^4)*listLqNorm (listInputReference n k) f := by
  obtain ⟨hρ,hSmall,hSepρ⟩:=sourceListRho_bounds hM
  have h:=actual_list_lemma_7 (sourceListK_ge16 hM) hk hρ hSmall hSepρ κ hSupp hf
  rwa [sourceListL_exact (by omega) n] at h

end Caloric.Actual
