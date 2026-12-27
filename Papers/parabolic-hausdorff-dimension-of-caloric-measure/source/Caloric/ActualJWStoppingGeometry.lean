import Caloric.ActualJWGridInclusion
import Caloric.ActualJWPeriodicGrid
/-! The real finite Jones--Wolff annulus algorithm's geometric
invariants. In this file the sole analytic information used to
select a square is that its current positive mass witnesses an
intersection with the active set. No final harmonic-measure
estimate is assumed. Source-only before kernel checking. -/
noncomputable section
open scoped Classical
namespace Caloric.Actual
open Set
namespace JWGridSquare
variable {N:ℕ}

theorem unitSide_le_of_cell_subset {P Q:JWGridSquare N}
    (h:P.cell⊆Q.cell):P.unitSide≤Q.unitSide:=by
  have hh:=expanded_endpoint_inclusion h (0:Fin 2)
  have hs:(P.unitSide:ℝ)≤Q.unitSide:=by
    unfold lower upper at hh
    push_cast at hh
    linarith [hh.1,hh.2]
  exact_mod_cast hs

theorem level_le_of_cell_subset {P Q:JWGridSquare N}
    (h:P.cell⊆Q.cell):Q.level≤P.level:=by
  by_contra H
  have hstrict:P.level<Q.level:=lt_of_not_ge H
  have hD:=strict_level_double_side hstrict
  have hs:=unitSide_le_of_cell_subset h
  have hp:=Q.unitSide_pos
  omega

/-- Given the active full annuli, a positive-intersection candidate
not allowed inside any active ancestor must be disjoint from the
expanded box of every active square at least as large as itself. -/
theorem candidate_disjoint_old_annulus {S:Finset (JWGridSquare N)}
    {k:ℕ}{P Q:JWGridSquare N}
    (hS:∀U∈S,∀V∈S,U≠V→Disjoint (U.expanded k) V.cell)
    (hNoAncestor:∀U∈S,¬Q.cell⊆U.cell)
    (hx:∃ x∈Q.cell,∃C∈S,x∈C.cell)
    (hP:P∈S)(hLevel:P.level≤Q.level):
    Disjoint (P.expanded k) Q.cell:=by
  rcases fine_cell_inside_or_disjoint_expanded hLevel k with hInside|hDisj
  · obtain ⟨x,hxQ,C,hCS,hxC⟩:=hx
    have hxp:=hInside hxQ
    by_cases hCP:C=P
    · subst C
      have hNested:=fine_cell_inside_or_disjoint_expanded hLevel 0
      rcases hNested with h|h
      · exact (hNoAncestor P hP h).elim
      · exact (Set.disjoint_left.mp h hxQ hxC).elim
    · exact (Set.disjoint_left.mp (hS P hP C hCS (fun h=>hCP h.symm)) hxp hxC).elim
  · exact hDisj.symm

theorem candidate_no_ancestor_initial_or_history
    {S H:Finset (JWGridSquare N)}{Q:JWGridSquare N}
    (hS:∀P∈S,(P.level:ℕ)=N∨P∈H)
    (hQfine:(Q.level:ℕ)<N)
    (hQH:∀P∈H,¬Q.cell⊆P.cell):
    ∀P∈S,¬Q.cell⊆P.cell:=by
  intro P hP hp
  rcases hS P hP with hL|hH
  · have hh:=level_le_of_cell_subset hp
    omega
  · exact hQH P hH hp

/-- Both old and new full annuli are free from every survivor. This
handles also the case of a protected old disk with a larger owner:
positive mass forbids a candidate in its already-empty annulus. -/
theorem survivor_mutual_annulus {S:Finset (JWGridSquare N)}
    {k:ℕ}{P Q:JWGridSquare N}
    (hS:∀U∈S,∀V∈S,U≠V→Disjoint (U.expanded k) V.cell)
    (hNoAncestor:∀U∈S,¬Q.cell⊆U.cell)
    (hx:∃ x∈Q.cell,∃C∈S,x∈C.cell)
    (hP:P∈survivors S Q k):
    Disjoint (P.expanded k) Q.cell∧Disjoint (Q.expanded k) P.cell:=by
  rcases le_total Q.level P.level with h|h
  · have hd:Disjoint (Q.expanded k) P.cell:=(survivor_fine_disjoint hP h).symm
    exact ⟨separation_disjoint_cells (separatedBy_reverse_of_smaller h
      (separatedBy_of_disjoint hd)),hd⟩
  · have hd:=candidate_disjoint_old_annulus hS hNoAncestor hx
      (survivors_subset S Q k hP) h
    exact ⟨hd,separation_disjoint_cells (separatedBy_reverse_of_smaller h
      (separatedBy_of_disjoint hd))⟩

theorem deleted_strictly_smaller {S:Finset (JWGridSquare N)}
    {k:ℕ}{P Q:JWGridSquare N}
    (hS:∀U∈S,∀V∈S,U≠V→Disjoint (U.expanded k) V.cell)
    (hNoAncestor:∀U∈S,¬Q.cell⊆U.cell)
    (hx:∃ x∈Q.cell,∃C∈S,x∈C.cell)
    (hP:P∈S)(hDeleted:P.cell⊆Q.expanded k):
    Q.level<P.level:=by
  by_contra H
  have h: P.level≤Q.level:=le_of_not_gt H
  have hd:=candidate_disjoint_old_annulus hS hNoAncestor hx hP h
  have hd':Disjoint (Q.expanded k) P.cell:=
    separation_disjoint_cells (separatedBy_reverse_of_smaller h (separatedBy_of_disjoint hd))
  obtain ⟨x,hxP⟩:=cell_nonempty P
  exact Set.disjoint_left.mp hd' (hDeleted hxP) hxP

theorem replacement_full_annuli {S:Finset (JWGridSquare N)}
    {k:ℕ}{Q:JWGridSquare N}
    (hS:∀U∈S,∀V∈S,U≠V→Disjoint (U.expanded k) V.cell)
    (hNoAncestor:∀U∈S,¬Q.cell⊆U.cell)
    (hx:∃ x∈Q.cell,∃C∈S,x∈C.cell):
    ∀P∈replacementCells S Q k,∀R∈replacementCells S Q k,
      P≠R→Disjoint (P.expanded k) R.cell:=by
  intro P hP R hR hne
  rcases Finset.mem_insert.mp hP with rfl|hP
  · rcases Finset.mem_insert.mp hR with rfl|hR
    · exact (hne rfl).elim
    · exact (survivor_mutual_annulus hS hNoAncestor hx hR).2
  · rcases Finset.mem_insert.mp hR with rfl|hR
    · exact (survivor_mutual_annulus hS hNoAncestor hx hP).1
    · exact hS P (survivors_subset S Q k hP) R (survivors_subset S Q k hR) hne

/-- The assignment of every initial closed square is preserved:
either the original square survives or its closed square is
contained in the doubled annulus of a retained modified square.
Deletion can only occur from a strictly smaller older square,
hence the doubled-cover transfer proved above applies at every
step, including arbitrarily long histories. -/
theorem replacement_preserves_original_cover
    {S H O:Finset (JWGridSquare N)}{k:ℕ}{Q:JWGridSquare N}
    (hS:∀U∈S,∀V∈S,U≠V→Disjoint (U.expanded k) V.cell)
    (hNoAncestor:∀U∈S,¬Q.cell⊆U.cell)
    (hx:∃ x∈Q.cell,∃C∈S,x∈C.cell)
    (hCover:∀P∈O,∃R∈S,
      (P=R∨R∈H)∧P.closedSquare 0⊆R.closedSquare (2*k)):
    ∀P∈O,∃R∈replacementCells S Q k,
      (P=R∨R∈insert Q H)∧P.closedSquare 0⊆R.closedSquare (2*k):=by
  intro P hP
  obtain ⟨R,hR,hRel,hIncl⟩:=hCover P hP
  by_cases hDel:R.cell⊆Q.expanded k
  · have hLevel:=deleted_strictly_smaller hS hNoAncestor hx hR hDel
    refine ⟨Q,Finset.mem_insert_self _ _,Or.inr (Finset.mem_insert_self _ _),?_⟩
    exact hIncl.trans (doubled_cover_of_deleted hDel (strict_level_double_side hLevel))
  · refine ⟨R,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hR,hDel⟩),?_ ,hIncl⟩
    exact hRel.imp id Finset.mem_insert_of_mem

end JWGridSquare
#print axioms JWGridSquare.level_le_of_cell_subset
#print axioms JWGridSquare.candidate_disjoint_old_annulus
#print axioms JWGridSquare.deleted_strictly_smaller
#print axioms JWGridSquare.replacement_full_annuli
#print axioms JWGridSquare.replacement_preserves_original_cover
end Caloric.Actual
