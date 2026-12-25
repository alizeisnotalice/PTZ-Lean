import R163.ActualRealDimension
import R163.ActualGKFromOddZero

/-! Real Barone–Basu receiver with explicit polynomial cuts and actual
projection-interior dimension. The remaining BB premise is the classical
quantitative count for three real polynomials; all complex-to-real,
degree and affine-cut details of R163 are supplied by Lean proofs. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def realAffineComponentPoly {n s : ℕ} (π : RealCoords n→ₗ[ℝ] RealCoords s)
    (t : RealCoords n) (i : Fin s) : RealPoly n :=
  (∑ j : Fin n,MvPolynomial.C (π (Pi.single j 1) i)*MvPolynomial.X j)-MvPolynomial.C (π t i)

theorem realAffineComponentPoly_eval {n s : ℕ} (π : RealCoords n→ₗ[ℝ] RealCoords s)
    (t x : RealCoords n) (i : Fin s) :
    MvPolynomial.eval x (realAffineComponentPoly π t i)=π (x-t) i := by
  rw [show π (x-t)=π x-π t by exact map_sub π x t]
  simp only [realAffineComponentPoly,map_sub,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,Pi.sub_apply]
  congr 1
  exact congrFun (congrArg (fun L : RealCoords n→ₗ[ℝ]RealCoords s=>L x)
    (realLinearMatrix_projection_eq π)) i

theorem realAffineComponentPoly_degree {n s : ℕ} (π : RealCoords n→ₗ[ℝ] RealCoords s)
    (t : RealCoords n) (i : Fin s) : (realAffineComponentPoly π t i).totalDegree≤1 := by
  unfold realAffineComponentPoly
  apply (totalDegree_sub _ _).trans
  rw [totalDegree_C,max_eq_left (Nat.zero_le _)]
  apply totalDegree_finsetSum_le
  intro j hj
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

def realAffinePullback {n s : ℕ} (π : RealCoords n→ₗ[ℝ]RealCoords s)
    (t : RealCoords n) (q : RealPoly s) : RealPoly n :=
  MvPolynomial.aeval (realAffineComponentPoly π t) q

theorem realAffinePullback_eval {n s : ℕ} (π : RealCoords n→ₗ[ℝ]RealCoords s)
    (t : RealCoords n) (q : RealPoly s) (x : RealCoords n) :
    MvPolynomial.eval x (realAffinePullback π t q)=MvPolynomial.eval (π (x-t)) q := by
  have H : (MvPolynomial.aeval x).comp (MvPolynomial.aeval (realAffineComponentPoly π t))=
      MvPolynomial.aeval (π (x-t)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact realAffineComponentPoly_eval π t x i
  exact congrArg (fun F : RealPoly s→ₐ[ℝ]ℝ=>F q) H

theorem realAffinePullback_degree {n s : ℕ} (π : RealCoords n→ₗ[ℝ]RealCoords s)
    (t : RealCoords n) (q : RealPoly s) : (realAffinePullback π t q).totalDegree≤q.totalDegree := by
  classical
  let F : RealPoly s→ₐ[ℝ]RealPoly n := MvPolynomial.aeval (realAffineComponentPoly π t)
  change (F q).totalDegree≤_
  have he : F q=∑ m∈q.support,F (MvPolynomial.monomial m (MvPolynomial.coeff m q)) := by
    rw [←map_sum,q.support_sum_monomial_coeff]
  rw [he]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,F,MvPolynomial.aeval_X,MvPolynomial.aeval_C,algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  have hsum : ∑ i : Fin s,(realAffineComponentPoly π t i^m i).totalDegree≤∑ i,m i := by
    apply Finset.sum_le_sum
    intro i hi
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (realAffineComponentPoly_degree π t i))
  apply hsum.trans
  have hsumEq : m.sum (fun _ e=>e)=∑ i,m i := Finsupp.sum_fintype _ _ (fun _=>rfl)
  rw [←hsumEq]
  exact le_totalDegree hm
  exact fun _=>pow_zero _

/-- Remaining Barone–Basu quantitative theorem in its genuine real-space
form, with actual polynomial degrees and real projection dimension. It is
an ordinary premise, and no proof of this theorem is asserted here. -/
def RealPolynomialComponentBound (n : ℕ) (C : ℝ) : Prop :=
  ∀ k B D : ℕ,2≤k→1≤B→4*B≤D→
    ∀ F P Q : RealPoly n,
      F.totalDegree≤2*B→ P.totalDegree≤D → Q.totalDegree≤D →
      ProjectionDimensionLE {x | MvPolynomial.eval x F=0} (k-1)→
      let X := {x | MvPolynomial.eval x F=0}∩
        {x | MvPolynomial.eval x P≠0}∩{x | MvPolynomial.eval x Q≠0}
      (componentsOf X).Finite ∧ ((componentsOf X).ncard:ℝ)≤C*(B:ℝ)^n*(D:ℝ)^(k-1)

theorem actual_componentCountBridge_of_real_BB {n : ℕ} {C : ℝ}
    (H : RealPolynomialComponentBound n C) : ComponentCountBridge n C := by
  intro k B D W hk hB hD hW hd F hF he π q hq t
  let P := realAffinePullback π.toLinearMap 0 q
  let Q := realAffinePullback π.toLinearMap t q
  have hP : P.totalDegree≤D := (realAffinePullback_degree _ _ _).trans hq
  have hQ : Q.totalDegree≤D := (realAffinePullback_degree _ _ _).trans hq
  have hdim : ProjectionDimensionLE {x | MvPolynomial.eval x F=0} (k-1) := by
    rw [he]
    exact actual_real_dimension_of_add_one_le hW (by omega) hd
  have hcut : realPart W∩π ⁻¹' {z | MvPolynomial.eval z q≠0}∩
      (fun x=>π (x-t)) ⁻¹' {z | MvPolynomial.eval z q≠0}=
      {x | MvPolynomial.eval x F=0}∩{x | MvPolynomial.eval x P≠0}∩
        {x | MvPolynomial.eval x Q≠0} := by
    rw [←he]
    ext x
    simp only [mem_inter_iff,mem_setOf_eq,mem_preimage,P,Q,realAffinePullback_eval,sub_zero,
      ContinuousLinearMap.coe_coe]
  change (componentsOf _).Finite ∧ _
  rw [hcut]
  exact H k B D hk hB hD F P Q hF hP hQ hdim

end
end R163.Actual

namespace R163.Actual
noncomputable section
attribute [local instance] Classical.propDecidable

structure RemainingClassicalFoundations (n : ℕ) where
  oddZero : FiniteOddZero
  C : ℝ
  C_pos : 0<C
  wallDegree : WallDegreeBridge n
  realBB : RealPolynomialComponentBound n C

def RemainingClassicalFoundations.completeFoundations {n : ℕ}
    (G : RemainingClassicalFoundations n) : RemainingFoundations n :=
  ⟨G.oddZero,G.C,G.C_pos,G.wallDegree,actual_componentCountBridge_of_real_BB G.realBB⟩

theorem actual_energy_epsilon_classical_foundations (n : ℕ) (G : RemainingClassicalFoundations n)
    (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ B : ℕ,1≤B → ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(exponent k+ε) :=
  actual_energy_epsilon_foundations n G.completeFoundations k ε hε

theorem actual_energy_log_classical_foundations (n : ℕ) (G : RemainingClassicalFoundations n)
    (k B : ℕ) (hk : 3≤k) (hB : 1≤B) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(A.card:ℝ)^(exponent k)*(Real.log (2+A.card))^L :=
  actual_energy_log_foundations n G.completeFoundations k B hk hB

end
end R163.Actual
