import Caloric.ActualJWCellPhysicalReplacement
/-! The finite original-cell disk conversion precedes the
largest-heavy stopping. Each original compact piece is replaced
exactly once; every other untouched or already-replaced piece
only gains mass. This finite induction records that the factor
1/16 is incurred once per piece, not once per stage.
Source-only; local mass statements will be discharged by the
actual compact replacement and genuine far-pole transfer. -/
noncomputable section
open scoped Classical ENNReal BigOperators
namespace Caloric.Actual
open Set MeasureTheory
namespace JWGridSquare
variable {N:ℕ}

def initialCellPiece (J:Finset (JWGridSquare N))
    (K:JWGridSquare N→Set (Fin 2→ℝ))(r:JWGridSquare N→ℝ)
    (Q:JWGridSquare N):Set (Fin 2→ℝ):=
  if Q∈J then Q.actualDisk (r Q) else K Q

def initialMixedObstacle (O J:Finset (JWGridSquare N))
    (K:JWGridSquare N→Set (Fin 2→ℝ))(r:JWGridSquare N→ℝ):Set (Fin 2→ℝ):=
  ⋃P∈O,initialCellPiece J K r P

theorem initialCellPiece_compact
    {J:Finset (JWGridSquare N)}{K:JWGridSquare N→Set (Fin 2→ℝ)}
    {r:JWGridSquare N→ℝ}{P:JWGridSquare N}(hK:IsCompact (K P)):
    IsCompact (initialCellPiece J K r P):=by
  unfold initialCellPiece
  split
  · exact P.actualDisk_isCompact _
  · exact hK

theorem initialMixedObstacle_compact
    (O J:Finset (JWGridSquare N))(K:JWGridSquare N→Set (Fin 2→ℝ))
    (r:JWGridSquare N→ℝ)(hK:∀P∈O,IsCompact (K P)):
    IsCompact (initialMixedObstacle O J K r):=
  O.finite_toSet.isCompact_biUnion (fun P hP=>initialCellPiece_compact (hK P hP))

theorem initialCellPiece_subset_closed (J:Finset (JWGridSquare N))
    (K:JWGridSquare N→Set (Fin 2→ℝ))(r:JWGridSquare N→ℝ)
    {P:JWGridSquare N}(hK:K P⊆P.closedSquare 0)
    (hr:r P<(P.unitSide:ℝ)/2):
    initialCellPiece J K r P⊆P.closedSquare 0:=by
  unfold initialCellPiece
  split
  · exact (actualDisk_subset_cell hr).trans (expanded_subset_closed P 0)
  · exact hK

theorem initialMixedObstacle_insert
    (O J:Finset (JWGridSquare N))(K:JWGridSquare N→Set (Fin 2→ℝ))
    (r:JWGridSquare N→ℝ){Q:JWGridSquare N}(hQ:Q∈O)(hNot:Q∉J):
    (initialMixedObstacle O J K r=K Q∪initialMixedObstacle (O.erase Q) J K r)∧
    (initialMixedObstacle O (insert Q J) K r=
      Q.actualDisk (r Q)∪initialMixedObstacle (O.erase Q) J K r):=by
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
      obtain ⟨hPo,hxP⟩:=Set.mem_iUnion.mp hP
      by_cases he:P=Q
      · subst P
        exact Or.inl (by simpa [initialCellPiece,hNot] using hxP)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
          ⟨Finset.mem_erase.mpr ⟨he,hPo⟩,hxP⟩⟩)
    · rintro (hx|hx)
      · exact Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr
          ⟨hQ,by simpa [initialCellPiece,hNot] using hx⟩⟩
      · obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
        obtain ⟨hPo,hxP⟩:=Set.mem_iUnion.mp hP
        exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨(Finset.mem_erase.mp hPo).2,hxP⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
      obtain ⟨hPo,hxP⟩:=Set.mem_iUnion.mp hP
      by_cases he:P=Q
      · subst P
        exact Or.inl (by simpa [initialCellPiece] using hxP)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
          ⟨Finset.mem_erase.mpr ⟨he,hPo⟩,by simpa [initialCellPiece,he] using hxP⟩⟩)
    · rintro (hx|hx)
      · exact Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr
          ⟨hQ,by simpa [initialCellPiece] using hx⟩⟩
      · obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
        obtain ⟨hPo,hxP⟩:=Set.mem_iUnion.mp hP
        obtain ⟨hne,hPo'⟩:=Finset.mem_erase.mp hPo
        exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
          ⟨hPo',by simpa [initialCellPiece,hne] using hxP⟩⟩

theorem initialMixedObstacle_empty
    (O:Finset (JWGridSquare N))(K:JWGridSquare N→Set (Fin 2→ℝ))
    (r:JWGridSquare N→ℝ):
    initialMixedObstacle O ∅ K r=⋃P∈O,K P:=by
  simp [initialMixedObstacle,initialCellPiece]

theorem initialMixedObstacle_full
    (O:Finset (JWGridSquare N))(K:JWGridSquare N→Set (Fin 2→ℝ))
    (r:JWGridSquare N→ℝ):
    initialMixedObstacle O O K r=obstacle O r:=by
  unfold initialMixedObstacle obstacle
  congr 1
  funext P
  by_cases hp:P∈O <;> simp [initialCellPiece,hp]

/-- Exact once-per-cell mass ledger, no cumulative multiplicative
loss in the number of initial cells. The nonnegative masses are
actual measure values below; this lemma isolates only the finite
induction used in the proof. -/
theorem initial_mass_ledger
    (O:Finset (JWGridSquare N))
    (w:Finset (JWGridSquare N)→JWGridSquare N→ℝ)
    {c:ℝ}(hc:0≤c)(hc1:c≤1)
    (hPos:∀J P,0≤w J P)
    (hStep:∀J⊆O,∀Q∈O,Q∉J→
      c*w J Q≤w (insert Q J) Q∧
      ∀P∈O,P≠Q→w J P≤w (insert Q J) P):
    ∀P∈O,c*w ∅ P≤w O P:=by
  have H:∀J⊆O,∀P∈O,
      (if P∈J then c*w ∅ P else w ∅ P)≤w J P:=by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | @insert Q J hNot ih =>
      intro hJO P hPO
      have hQ:Q∈O:=hJO (Finset.mem_insert_self _ _)
      have hJ:J⊆O:=fun x hx=>hJO (Finset.mem_insert_of_mem hx)
      obtain ⟨hOwn,hOther⟩:=hStep J hJ Q hQ hNot
      have hOld:=ih hJ P hPO
      by_cases h:P=Q
      · subst P
        simp only [hNot,if_false] at hOld
        simp only [Finset.mem_insert_self,if_true]
        exact (mul_le_mul_of_nonneg_left hOld hc).trans hOwn
      · simpa [h] using hOld.trans (hOther P hPO h)
  intro P hP
  simpa [hP] using H O (Finset.Subset.refl O) P hP

end JWGridSquare
#print axioms JWGridSquare.initialMixedObstacle_insert
#print axioms JWGridSquare.initialMixedObstacle_full
#print axioms JWGridSquare.initial_mass_ledger
end Caloric.Actual
