import R163.ActualAlgebraicProduct

/-! Recursively packed finite coordinate powers, with exact algebraic
dimension and independent real/complex coordinate witness maps. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def tupleAmbient (n:ℕ):ℕ → ℕ
  | 0=>0
  | r+1=>n+tupleAmbient n r

def tupleVar (n:ℕ):(r:ℕ) → Fin r → Fin n → Fin (tupleAmbient n r)
  | 0,i=>Fin.elim0 i
  | r+1,i=>Fin.cases (fun j=>Fin.castAdd (tupleAmbient n r) j)
      (fun h j=>Fin.natAdd n (tupleVar n r h j)) i

def tupleCoord {n r:ℕ} (z:ComplexCoords (tupleAmbient n r)) (i:Fin r):ComplexCoords n:=
  fun j=>z (tupleVar n r i j)

def tuplePack {n:ℕ}:(r:ℕ) → (Fin r → ComplexCoords n) → ComplexCoords (tupleAmbient n r)
  | 0,_=>0
  | r+1,x=>blockPack (x 0) (tuplePack r (fun i=>x i.succ))

def tuplePower {n:ℕ} (V:Set (ComplexCoords n)):(r:ℕ) → Set (ComplexCoords (tupleAmbient n r))
  | 0=>univ
  | r+1=>actualProduct V (tuplePower V r)

@[simp] theorem tupleCoord_pack {n:ℕ} (r:ℕ) (x:Fin r → ComplexCoords n):
    tupleCoord (tuplePack r x)=x := by
  induction r with
  | zero=>funext i;exact Fin.elim0 i
  | succ r ih=>
    funext i j
    cases i using Fin.cases with
    | zero=>simp [tupleCoord,tuplePack,tupleVar,blockPack]
    | succ i=>
      change blockRight (blockPack (x 0) (tuplePack r (fun h=>x h.succ))) (tupleVar n r i j)=x i.succ j
      rw [blockRight_pack]
      exact congrFun (congrFun (ih (fun h=>x h.succ)) i) j

@[simp] theorem tuplePack_coords {n:ℕ} (r:ℕ) (z:ComplexCoords (tupleAmbient n r)):
    tuplePack r (tupleCoord z)=z := by
  induction r with
  | zero=>funext i;exact Fin.elim0 i
  | succ r ih=>
    change blockPack (blockLeft z) (tuplePack r (tupleCoord (blockRight z)))=z
    rw [ih,blockPack_parts]

theorem tuplePower_membership {n:ℕ} (V:Set (ComplexCoords n)) (r:ℕ)
    (z:ComplexCoords (tupleAmbient n r)):
    z∈tuplePower V r ↔ ∀ i:Fin r,tupleCoord z i∈V := by
  induction r with
  | zero=>simp [tuplePower]
  | succ r ih=>
    change (blockLeft z∈V∧blockRight z∈tuplePower V r) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h0,hr⟩ i
      cases i using Fin.cases with
      | zero=>exact h0
      | succ j=>exact hr j
    · intro H
      exact ⟨H 0,fun i=>H i.succ⟩

theorem tuplePower_finite {n:ℕ} {V:Set (ComplexCoords n)} (hV:V.Finite) (r:ℕ):
    (tuplePower V r).Finite := by
  induction r with
  | zero=>change (univ:Set (ComplexCoords 0)).Finite;exact Set.toFinite _
  | succ r ih=>
    apply ((hV.prod ih).image (fun p:ComplexCoords n×ComplexCoords (tupleAmbient n r)=>blockPack p.1 p.2)).subset
    intro z hz
    exact ⟨(blockLeft z,blockRight z),hz,blockPack_parts z⟩

theorem tuplePower_irred_dim {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞)) (r:ℕ):
    IsIrreducibleAlgebraic (tuplePower V r)∧
      complexDimension (tuplePower V r)=((r*d:ℕ):WithBot ℕ∞) := by
  induction r with
  | zero=>
    change IsIrreducibleAlgebraic (univ:Set (ComplexCoords 0))∧complexDimension (univ:Set (ComplexCoords 0))=_
    have hu:vanishingIdeal (univ:Set (ComplexCoords 0))=⊥:=actual_vanishingIdeal_univ _
    refine ⟨⟨by unfold IsAlgebraic;rw [hu,zeroLocus_bot];rfl,hu.symm ▸ Ideal.bot_prime⟩,?_⟩
    unfold complexDimension
    rw [hu,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim]
    simp
  | succ r ih=>
    change IsIrreducibleAlgebraic (actualProduct V (tuplePower V r))∧_
    refine ⟨actual_product_irreducible hV ih.1,?_⟩
    change complexDimension (actualProduct V (tuplePower V r))=_
    rw [actual_product_dimension hV ih.1 hd ih.2]
    simp [Nat.succ_mul,add_comm]

end
end R163.Actual
