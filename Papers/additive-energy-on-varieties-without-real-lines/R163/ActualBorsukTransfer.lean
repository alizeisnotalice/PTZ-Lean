import R163.ActualBorsukUlam
import R163.ActualBBReceiver

/-! The former odd-map zero premise is discharged by the actual
finite-dimensional Borsuk--Ulam proof. Only the identified degree and
real component count inputs remain. -/
namespace R163.Actual
noncomputable section
attribute [local instance] Classical.propDecidable

theorem actual_polynomial_partition_unconditional (n:ℕ) :
    PolynomialPartitionBridge n (partitionConstant n) :=
  actual_polynomialPartitionBridge_of_odd_zero finiteOddZero_proved n

structure RemainingDegreeFoundations (n:ℕ) where
  C : ℝ
  C_pos : 0<C
  wallDegree : WallDegreeBridge n
  realBB : RealPolynomialComponentBound n C

def RemainingDegreeFoundations.complete {n:ℕ} (G:RemainingDegreeFoundations n) :
    RemainingClassicalFoundations n :=
  ⟨finiteOddZero_proved,G.C,G.C_pos,G.wallDegree,G.realBB⟩

theorem actual_energy_epsilon_degree_foundations (n : ℕ) (G : RemainingDegreeFoundations n)
    (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ B : ℕ,1≤B → ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(exponent k+ε) :=
  actual_energy_epsilon_classical_foundations n G.complete k ε hε

theorem actual_energy_log_degree_foundations (n : ℕ) (G : RemainingDegreeFoundations n)
    (k B : ℕ) (hk : 3≤k) (hB : 1≤B) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(A.card:ℝ)^(exponent k)*(Real.log (2+A.card))^L :=
  actual_energy_log_classical_foundations n G.complete k B hk hB

end
end R163.Actual
