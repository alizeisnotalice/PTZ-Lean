import R407.ActualCoefficientRecovery
import R407.ActualNoncommutativeCore
namespace R407
open MeasureTheory Matrix Set
open scoped ENNReal ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 1000000

lemma finiteSchatten_nonneg {I:Type*} [Fintype I] [DecidableEq I]
    (p:ℝ) (A:Matrix I I ℂ) : 0≤finiteSchatten p A := by
  unfold finiteSchatten
  exact Real.rpow_nonneg (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg
    ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) _)) _

lemma finiteSchatten_zero {I:Type*} [Fintype I] [DecidableEq I]
    {p:ℝ} (hp:0<p) : finiteSchatten p (0:Matrix I I ℂ)=0 := by
  unfold finiteSchatten
  have hz (i:I) :
    ((Matrix.posSemidef_conjTranspose_mul_self (0:Matrix I I ℂ)).1.eigenvalues i)=0 := by
    rw [Matrix.IsHermitian.eigenvalues_eq]
    simp
  simp_rw [hz]
  have hz1 : Real.rpow 0 (p/2)=0 := Real.zero_rpow (by positivity)
  have hz2 : Real.rpow 0 (1/p)=0 := Real.zero_rpow (by positivity)
  rw [hz1,Finset.sum_const_zero,hz2]

section SimpleFields
variable {X I K:Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
variable [Fintype K] [DecidableEq K]
variable (μ:Measure X) (S:K→Set X) (A:K→Matrix I I ℂ)

def actualSimpleMatrix (x:X) : Matrix I I ℂ :=
  ∑ k, (S k).indicator (fun _=>A k) x

lemma simpleMatrix_on (hS:Pairwise (fun a b => Disjoint (S a) (S b))) (k:K) {x:X} (hx:x∈S k) :
    actualSimpleMatrix S A x=A k := by
  unfold actualSimpleMatrix
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hx _
  · intro j hj hjk
    exact Set.indicator_of_notMem (fun hxj=>(Set.disjoint_left.mp (hS hjk)) hxj hx) _
  · simp

lemma simpleMatrix_off {x:X} (hx:∀k,x∉S k) :
    actualSimpleMatrix S A x=0 := by
  unfold actualSimpleMatrix
  simp only [Set.indicator_of_notMem (hx _),Finset.sum_const_zero]

/-- The actual integral of the p-th power of the finite, genuinely
spectral Schatten norm on a simple matrix field. -/
theorem actualSimpleMatrix_integral {p:ℝ} (hp:0<p)
    (hS:Pairwise (fun a b => Disjoint (S a) (S b))) (hm:∀k,MeasurableSet (S k)) (hf:∀k,μ (S k)<∞) :
    (∫ x, (finiteSchatten p (actualSimpleMatrix S A x))^p ∂μ) =
      ∑ k, (μ (S k)).toReal * (finiteSchatten p (A k))^p := by
  have hfun : (fun x=> (finiteSchatten p (actualSimpleMatrix S A x))^p) =
      fun x=>∑k,(S k).indicator (fun _=>(finiteSchatten p (A k))^p) x := by
    funext x
    by_cases hx:∃k,x∈S k
    · obtain ⟨k,hk⟩:=hx
      rw [simpleMatrix_on S A hS k hk,Finset.sum_eq_single k]
      · rw [Set.indicator_of_mem hk]
      · intro j hj hjk
        exact Set.indicator_of_notMem (fun hxj=>(Set.disjoint_left.mp (hS hjk)) hxj hk) _
      · simp
    · push_neg at hx
      rw [simpleMatrix_off S A hx,finiteSchatten_zero hp,Real.zero_rpow hp.ne']
      simp only [Set.indicator_of_notMem (hx _),Finset.sum_const_zero]
  rw [hfun,integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_indicator (hm k),integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  · intro k hk
    rw [integrable_indicator_iff (hm k)]
    exact integrableOn_const (hs:=(hf k).ne)

def actualSimpleSchatten (p:ℝ) : ℝ :=
  (∫ x, (finiteSchatten p (actualSimpleMatrix S A x))^p ∂μ)^(1/p)

theorem actualSimpleSchatten_eq {p:ℝ} (hp:0<p) (hS:Pairwise (fun a b => Disjoint (S a) (S b)))
    (hm:∀k,MeasurableSet (S k)) (hf:∀k,μ (S k)<∞) :
    actualSimpleSchatten μ S A p=
      (∑k,(μ (S k)).toReal*(finiteSchatten p (A k))^p)^(1/p) := by
  unfold actualSimpleSchatten
  rw [actualSimpleMatrix_integral μ S A hp hS hm hf]

end SimpleFields

variable {Γ:Type*} [Group Γ]
variable {X:Type*} [MeasurableSpace X] (μ:Measure X)

theorem simple_field_Schur_bound_iff {p C:ℝ} (hp:0<p) (hC:0≤C)
    (E:Set X) (hE:MeasurableSet E) (hEpos:0<μ E) (hEfin:μ E<∞)
    (m:Γ→ℂ) :
    (∀ (n l:ℕ) (ι:Fin n ↪ Γ) (M:Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ),
      finiteSchatten p (schurAmplify m ι M)≤C*finiteSchatten p M) ↔
    (∀ (n l N:ℕ) (ι:Fin n ↪ Γ) (S:Fin N→Set X)
       (M:Fin N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ),
       Pairwise (fun a b => Disjoint (S a) (S b)) → (∀k,MeasurableSet (S k)) →
       (∀k,μ (S k)<∞) →
       actualSimpleSchatten μ S (fun k=>schurAmplify m ι (M k)) p ≤
         C * actualSimpleSchatten μ S M p) := by
  constructor
  · intro H n l N ι S M hS hm hf
    rw [actualSimpleSchatten_eq μ S _ hp hS hm hf,actualSimpleSchatten_eq μ S _ hp hS hm hf]
    have hpow : ∑k,(μ (S k)).toReal*(finiteSchatten p (schurAmplify m ι (M k)))^p ≤
      C^p * ∑k,(μ (S k)).toReal*(finiteSchatten p (M k))^p := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have h1 := Real.rpow_le_rpow (finiteSchatten_nonneg p _) (H n l ι (M k)) hp.le
      rw [Real.mul_rpow hC (finiteSchatten_nonneg p _)] at h1
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
    have hsum : 0≤∑k,(μ (S k)).toReal*(finiteSchatten p (M k))^p := by
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (finiteSchatten_nonneg p _) _)
    have h0 : 0≤∑k,(μ (S k)).toReal*(finiteSchatten p (schurAmplify m ι (M k)))^p := by
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (finiteSchatten_nonneg p _) _)
    have h2 := Real.rpow_le_rpow h0 hpow (by positivity : 0≤1/p)
    rw [Real.mul_rpow (Real.rpow_nonneg hC _) hsum,←Real.rpow_mul hC,
      show p*(1/p)=1 by field_simp,Real.rpow_one] at h2
    exact h2
  · intro H n l ι M
    let S:Fin 1→Set X:=fun _=>E
    let A:Fin 1→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ:=fun _=>M
    have hs : Pairwise (fun a b => Disjoint (S a) (S b)) := fun x y h=>False.elim (h (Subsingleton.elim x y))
    have hh := H n l 1 ι S A hs (fun _=>hE) (fun _=>hEfin)
    rw [actualSimpleSchatten_eq μ S _ hp hs (fun _=>hE) (fun _=>hEfin),
      actualSimpleSchatten_eq μ S _ hp hs (fun _=>hE) (fun _=>hEfin)] at hh
    simp only [Fin.sum_univ_one,S,A] at hh
    have hw:0<(μ E).toReal:=ENNReal.toReal_pos hEpos.ne' hEfin.ne
    rw [Real.mul_rpow hw.le (Real.rpow_nonneg (finiteSchatten_nonneg p _) _),
      Real.mul_rpow hw.le (Real.rpow_nonneg (finiteSchatten_nonneg p _) _),
      ←Real.rpow_mul (finiteSchatten_nonneg p _),←Real.rpow_mul (finiteSchatten_nonneg p _),
      show p*(1/p)=1 by field_simp,Real.rpow_one,Real.rpow_one,mul_left_comm C] at hh
    exact (mul_le_mul_left (Real.rpow_pos_of_pos hw _)).mp hh

/-- All amplified finite simple-field norm bounds over any actual positive
Borel transversal are exactly the bounds on genuine finite Schatten matrices. -/
theorem simple_field_Schur_bound_on_domain {p C:ℝ} (hp:0<p) (hC:0≤C)
    [SigmaFinite μ] (D:Set X) (hD:MeasurableSet D) (hDpos:0<μ D)
    (m:Γ→ℂ) :
    (∀ (n l:ℕ) (ι:Fin n ↪ Γ) (M:Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ),
      finiteSchatten p (schurAmplify m ι M)≤C*finiteSchatten p M) ↔
    (∀ (n l N:ℕ) (ι:Fin n ↪ Γ) (S:Fin N→Set X)
       (M:Fin N→Matrix (Fin n×Fin l) (Fin n×Fin l) ℂ),
       Pairwise (fun a b=>Disjoint (S a) (S b)) → (∀k,MeasurableSet (S k)) →
       (∀k,(μ.restrict D) (S k)<∞) →
       actualSimpleSchatten (μ.restrict D) S (fun k=>schurAmplify m ι (M k)) p ≤
         C * actualSimpleSchatten (μ.restrict D) S M p) := by
  obtain ⟨E,hE,hED,hEpos,hEfin⟩:=Measure.exists_subset_measure_lt_top hD hDpos
  have hμE : (μ.restrict D) E=μ E := by rw [Measure.restrict_apply hE,Set.inter_eq_left.mpr hED]
  exact simple_field_Schur_bound_iff (μ.restrict D) hp hC E hE (by rwa [hμE]) (by rwa [hμE]) m

end
end R407
