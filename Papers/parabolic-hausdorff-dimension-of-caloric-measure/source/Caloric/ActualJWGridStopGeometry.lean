import Caloric.ActualJWGridGeometry
import Mathlib.Analysis.Normed.Lp.PiLp

/-! Geometry for the protected Jones--Wolff disk replacement.
The ownership squares are half-open, but the actual obstacles are
closed Euclidean disks strictly inside their ownership squares.
An older larger square with an empty B-annulus cannot have its disk
cut by a new smaller square lying wholly outside that annulus.
The exact finite operations remove whole objects, never parts of
protected disks. Source-only candidate. -/
noncomputable section
open scoped BigOperators Classical
namespace Caloric.Actual
open Set Metric MeasureTheory
namespace JWGridSquare
variable {N:ℕ}

def actualDisk (Q:JWGridSquare N) (r:ℝ):Set (Fin 2→ℝ):=
  {x|‖WithLp.toLp 2 (x-Q.center)‖≤r}

theorem actualDisk_subset_cell {Q:JWGridSquare N} {r:ℝ}
    (hr:r<(Q.unitSide:ℝ)/2) : Q.actualDisk r⊆Q.cell:=by
  intro x hx i
  have hN:‖WithLp.toLp 2 (x-Q.center)‖≤r:=hx
  have hi:|x i-Q.center i|≤r:=by
    have h := PiLp.norm_apply_le (p:=2) (WithLp.toLp 2 (x-Q.center)) i
    have h' : |x i-Q.center i|≤‖WithLp.toLp 2 (x-Q.center)‖:=by simpa [Real.norm_eq_abs] using h
    exact h'.trans hN
  have hAbs:=abs_le.mp hi
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  simp [cell,expanded,center] at hAbs ⊢
  push_cast
  constructor <;> nlinarith [hAbs.1,hAbs.2,hr]

/-- Separation of the closed expanded boxes is stronger than
disjointness of ownership squares. The non-strict inequality is
sufficient for the open/half-open convention and for strict disks. -/
def separatedBy (P Q:JWGridSquare N) (k:ℕ):Prop:=
  ∃i:Fin 2, ((k:ℝ)+1/2)*(P.unitSide:ℝ)+(Q.unitSide:ℝ)/2
    ≤|P.center i-Q.center i|

theorem unitSide_antitone {P Q:JWGridSquare N}(h:P.level≤Q.level):
    Q.unitSide≤P.unitSide:=by
  rw [unitSide_ratio h]
  have h1 : (1:ℤ)≤2^((Q.level:ℕ)-(P.level:ℕ)):=by
    have hp : 0<(2:ℤ)^((Q.level:ℕ)-(P.level:ℕ)):=by positivity
    omega
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (unitSide_pos Q).le]

theorem separatedBy_reverse_of_smaller {P Q:JWGridSquare N} {k:ℕ}
    (h:P.level≤Q.level)(hsep:P.separatedBy Q k):
    Q.separatedBy P k:=by
  obtain ⟨i,hi⟩:=hsep
  refine ⟨i,?_⟩
  have hSide : (Q.unitSide:ℝ)≤P.unitSide:=by exact_mod_cast unitSide_antitone h
  have hk:0≤(k:ℝ):=by positivity
  rw [abs_sub_comm]
  exact (by nlinarith [mul_nonneg hk (sub_nonneg.mpr hSide)] :
      ((k:ℝ)+1/2)*(Q.unitSide:ℝ)+(P.unitSide:ℝ)/2
      ≤((k:ℝ)+1/2)*(P.unitSide:ℝ)+(Q.unitSide:ℝ)/2).trans hi

theorem separation_disjoint_cells {P Q:JWGridSquare N} {k:ℕ}
    (hsep:P.separatedBy Q k):
    Disjoint (P.expanded k) Q.cell:=by
  obtain ⟨i,hi⟩:=hsep
  apply Set.disjoint_left.mpr
  intro x hp hq
  have hP:=hp i
  have hQ:=hq i
  simp [expanded] at hP
  simp [cell,expanded] at hQ
  push_cast at hP hQ
  rcases le_total (P.center i) (Q.center i) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hi
    unfold center at hi
    nlinarith [hP.2,hQ.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hi
    unfold center at hi
    nlinarith [hP.1,hQ.2]

/-- Remove only ownership cells lying wholly inside the selected
square or its annulus, according to Special Rule 2; then insert
the new selected cell. A cell not contained in the annulus is never
partially deleted. -/
def survivors (S:Finset (JWGridSquare N))(Q:JWGridSquare N)(k:ℕ):
    Finset (JWGridSquare N):=S.filter (fun P=>¬P.cell⊆Q.expanded k)

def replacementCells (S:Finset (JWGridSquare N))(Q:JWGridSquare N)(k:ℕ):
    Finset (JWGridSquare N):=insert Q (survivors S Q k)

theorem survivor_fine_disjoint {S:Finset (JWGridSquare N)}{P Q:JWGridSquare N}{k:ℕ}
    (hP:P∈survivors S Q k)(h:Q.level≤P.level):
    Disjoint P.cell (Q.expanded k):=by
  have hn:¬P.cell⊆Q.expanded k:=(Finset.mem_filter.mp hP).2
  exact (fine_cell_inside_or_disjoint_expanded h k).resolve_left hn

theorem survivors_subset (S:Finset (JWGridSquare N))(Q:JWGridSquare N)(k:ℕ):
    survivors S Q k⊆S:=Finset.filter_subset _ _

theorem survivor_not_selected (S:Finset (JWGridSquare N))(Q:JWGridSquare N)(k:ℕ):
    Q∉survivors S Q k:=fun h=>(Finset.mem_filter.mp h).2 (cell_subset_expanded Q k)

theorem replacementCells_disjoint {S:Finset (JWGridSquare N)}{Q:JWGridSquare N}{k:ℕ}
    (hS:(S:Set (JWGridSquare N)).Pairwise (fun P P'=>Disjoint P.cell P'.cell))
    (hAncestor:∀P∈S,Q.cell⊆P.cell→Q=P):
    ((replacementCells S Q k:Set (JWGridSquare N))).Pairwise
      (fun P P'=>Disjoint P.cell P'.cell):=by
  have hDisj(P:JWGridSquare N)(hp:P∈survivors S Q k):Disjoint Q.cell P.cell:=by
    rcases cells_nested_or_disjoint P Q with h|h|h
    · exact ((Finset.mem_filter.mp hp).2 (h.trans (cell_subset_expanded Q k))).elim
    · have he:=hAncestor P (survivors_subset S Q k hp) h
      exact (survivor_not_selected S Q k (he.symm ▸ hp)).elim
    · exact h.symm
  intro P hP P' hP' hne
  have hp:=Finset.mem_insert.mp hP
  have hp':=Finset.mem_insert.mp hP'
  rcases hp with rfl|hp <;> rcases hp' with rfl|hp'
  · exact (hne rfl).elim
  · exact hDisj P' hp'
  · exact (hDisj P hp).symm
  · exact hS (survivors_subset S Q k hp) (survivors_subset S Q k hp') hne

end JWGridSquare
#print axioms JWGridSquare.actualDisk_subset_cell
#print axioms JWGridSquare.separatedBy_reverse_of_smaller
#print axioms JWGridSquare.survivor_fine_disjoint
#print axioms JWGridSquare.replacementCells_disjoint
end Caloric.Actual
