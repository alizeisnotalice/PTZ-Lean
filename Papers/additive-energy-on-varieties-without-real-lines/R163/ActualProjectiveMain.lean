import R163.ActualProjectiveBridge

/-! Main theorem with the manuscript's genuine total projective degree
convention. The intermediate affine budget has polynomial inflation,
which is absorbed in the existential degree exponent. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def ProjectiveIrredBudget {n:ℕ} (k B:ℕ) (V:Set (ComplexCoords n)) : Prop :=
  IsIrreducibleAlgebraic V∧complexDimension V=(k:WithBot ℕ∞)∧1≤B∧ProjectiveDegreeLE V k B

/-- Finite irreducible algebraic cover of dimension at most k, whose
component degrees in the generic projective intersection convention
sum to at most B. The cover can consist of the irreducible components;
allowing redundant components only strengthens the conclusion. -/
def ProjectiveVarietyBudget {n:ℕ} (k B:ℕ) (V:Set (ComplexCoords n)) : Prop :=
  ∃ (m:ℕ) (part:Fin m → Set (ComplexCoords n)) (d b:Fin m → ℕ),
    V=⋃ i,part i ∧ (∀ i,d i≤k∧ProjectiveIrredBudget (d i) (b i) (part i))∧∑ i,b i≤B

theorem projectiveIrred_to_affine {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V):
    IrredBudget k (B^(2^n-1)) V := by
  obtain ⟨m,P,hPV,hP⟩:=actual_projective_lowDegree_equations hV.1 hV.2.1 hV.2.2.2
  refine ⟨hV.1,hV.2.1,Nat.one_le_pow _ _ (by have hb:=hV.2.2.1;omega),?_⟩
  rw [←hPV]
  exact equations_finite_section_degree P hV.2.2.1 hP

theorem projectiveVariety_to_affine {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget k B V):
    VarietyBudget k (B^(2^n)) V := by
  obtain ⟨m,P,d,b,hV,hP,hB⟩:=hV
  let b' := fun i=>b i^(2^n-1)
  refine ⟨m,P,d,b',hV,fun i=>⟨(hP i).1,projectiveIrred_to_affine (hP i).2⟩,?_⟩
  have hm:m≤B:=by
    calc m=∑ _i:Fin m, (1:ℕ):=by simp
      _≤∑ i,b i:=Finset.sum_le_sum (fun i _=>(hP i).2.2.2.1)
      _≤B:=hB
  have hb:∀ i,b i≤B:=fun i=>(Finset.single_le_sum (fun j _=>Nat.zero_le (b j)) (Finset.mem_univ i)).trans hB
  calc
    ∑ i,b' i≤∑ _i:Fin m,B^(2^n-1):=Finset.sum_le_sum (fun i _=>Nat.pow_le_pow_left (hb i) _)
    _=m*B^(2^n-1):=by simp
    _≤B*B^(2^n-1):=Nat.mul_le_mul_right _ hm
    _=B^(2^n):=by rw [mul_comm,←pow_succ]; congr 1; have H:0<(2:ℕ)^n:=pow_pos (by decide) _;omega

/-- R163 Version 10 Theorem 1.1, first assertion, actual arbitrary complex
affine varieties in the generic projective degree convention, and all
finite real inputs with no real affine line in the locus. -/
theorem R163_V10_theorem_1_1_eps (n k:ℕ) (ε:ℝ) (hε:0<ε):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ B:ℕ,1≤B→∀ V:Set (ComplexCoords n),ProjectiveVarietyBudget k B V→
        ¬ContainsRealLine (realPart V)→∀ A:Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V→
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(R163.PolyWall.exponent k+ε) := by
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_epsilon_unconditional n k ε hε
  refine ⟨C,((2:ℕ)^n:ℝ)*L,hC,mul_nonneg (by positivity) hL,?_⟩
  intro B hB V hV hl A hA
  have h:=H (B^(2^n)) (Nat.one_le_pow _ _ (by omega)) V (projectiveVariety_to_affine hV) hl A hA
  rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity : (0:ℝ)≤B)] at h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

/-- R163 Version 10 Theorem 1.1, second assertion, identical dimension
exponent with a logarithmic factor and constants depending only on n,k,B. -/
theorem R163_V10_theorem_1_1_log (n k B:ℕ) (hk:3≤k) (hB:1≤B):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ V:Set (ComplexCoords n),ProjectiveVarietyBudget k B V→
        ¬ContainsRealLine (realPart V)→∀ A:Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V→
          (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent k)*(Real.log (2+A.card))^L := by
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_log_unconditional n k (B^(2^n)) hk (Nat.one_le_pow _ _ (by omega))
  exact ⟨C,L,hC,hL,fun V hV hl A hA=> H V (projectiveVariety_to_affine hV) hl A hA⟩

end
end R163.Actual
