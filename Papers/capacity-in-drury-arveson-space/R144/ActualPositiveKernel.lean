import R144.Kernel
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Completion

/-! Genuine positive definiteness of the Drury--Arveson kernel, rather than
assuming the finite real/complex quadratic-form positivity used in the old
source. -/
namespace R144.Actual
open Complex Set
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix ComplexOrder
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Ball (H : Type*) [NormedAddCommGroup H] := {x : H // x∈openUnitBall H}

/-- Gram quadratic identity for any genuine finite family of Hilbert vectors. -/
theorem gram_quadratic {ι : Type*} [Fintype ι] (x : ι→H) (c : ι→ℂ) :
    ∑ i, ∑ j, conj (c i) * c j * ⟪x i,x j⟫_ℂ =
      ⟪∑ i,c i • x i, ∑ j,c j • x j⟫_ℂ := by
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [inner_smul_left,inner_smul_right]
  ring

lemma gram_psd {ι : Type*} [Fintype ι] (x : ι→H) :
    (Matrix.of (fun i j => ⟪x i,x j⟫_ℂ)).PosSemidef := by
  constructor
  · ext i j
    change conj ⟪x j,x i⟫_ℂ = ⟪x i,x j⟫_ℂ
    exact inner_conj_symm _ _
  · intro c
    change 0≤∑ i, conj (c i) * ∑ j,⟪x i,x j⟫_ℂ*c j
    simp_rw [Finset.mul_sum]
    have h : (∑ i,∑ j,conj (c i)*(⟪x i,x j⟫_ℂ*c j)) =
        ∑ i,∑ j,conj (c i)*c j*⟪x i,x j⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [h,gram_quadratic]
    exact RCLike.nonneg_iff.mpr ⟨inner_self_nonneg,inner_self_im _⟩

/-- Entrywise powers of a true Gram kernel have positive quadratic forms.
This proof uses the finite matrix Gram square-root factor only once, then
a direct product-coordinate expansion. -/
theorem gram_power_real_nonneg {ι : Type*} [Fintype ι] (x : ι→H)
    (m : ℕ) (c : ι→ℂ) :
    0≤(∑ i,∑ j,conj (c i)*c j*⟪x i,x j⟫_ℂ^m).re := by
  classical
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (gram_psd x)
  have hfield : ∀ i j,⟪x i,x j⟫_ℂ=∑ t,conj (B t i)*B t j := by
    intro i j
    have hh := congrFun (congrFun hB i) j
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply] using hh
  induction m generalizing c with
  | zero =>
    simp only [pow_zero,mul_one]
    have h : (∑ i,∑ j,conj (c i)*c j) = conj (∑ i,c i)*(∑ j,c j) := by
      simp [Finset.mul_sum,Finset.sum_mul, map_sum]
      exact Finset.sum_comm
    rw [h]
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  | succ m ih =>
    have h : (∑ i,∑ j,conj (c i)*c j*⟪x i,x j⟫_ℂ^(m+1)) =
        ∑ t,∑ i,∑ j,conj (c i*B t i)*(c j*B t j)*⟪x i,x j⟫_ℂ^m := by
      calc
        _ = ∑ i,∑ j,∑ t,conj (c i*B t i)*(c j*B t j)*⟪x i,x j⟫_ℂ^m := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          calc
            _ = (conj (c i)*c j*⟪x i,x j⟫_ℂ^m)*(∑ t,conj (B t i)*B t j) := by
              rw [←hfield,pow_succ]; ring
            _ = _ := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro t ht
              rw [map_mul]
              ring
          -- End of the local product expansion.
        _ = ∑ i,∑ t,∑ j,conj (c i*B t i)*(c j*B t j)*⟪x i,x j⟫_ℂ^m := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    rw [h,Complex.re_sum]
    exact Finset.sum_nonneg (fun t _=>ih (fun i=>c i * B t i))

/-- Positive definiteness for the actual Drury kernel by a convergent
geometric Gram-power sum, for every finite family in the open unit ball. -/
theorem K_quadratic_real_nonneg {ι : Type*} [Fintype ι]
    (x : ι→Ball H) (c : ι→ℂ) :
    0≤(∑ i,∑ j,conj (c i)*c j*K (x i).val (x j).val).re := by
  have hsum : HasSum
      (fun m : ℕ=>∑ i,∑ j,conj (c i)*c j*⟪(x i).val,(x j).val⟫_ℂ^m)
      (∑ i,∑ j,conj (c i)*c j*K (x i).val (x j).val) := by
    apply hasSum_sum
    intro i hi
    apply hasSum_sum
    intro j hj
    exact (hasSum_geometric_of_norm_lt_one (inner_norm_lt_one (x i).property (x j).property)).mul_left _
  have hs : HasSum
      (fun m : ℕ=>(∑ i,∑ j,conj (c i)*c j*⟪(x i).val,(x j).val⟫_ℂ^m).re)
      (∑ i,∑ j,conj (c i)*c j*K (x i).val (x j).val).re :=
    Complex.reCLM.hasSum hsum
  rw [←hs.tsum_eq]
  exact tsum_nonneg (fun m=>gram_power_real_nonneg (fun i=>(x i).val) m c)

end
end R144.Actual
