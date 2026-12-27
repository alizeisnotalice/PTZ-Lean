import Caloric.ActualJWStoppingGeometry
import Mathlib.Logic.Relation

/-! Actual finite disk configurations for the Jones--Wolff stopping
process. The geometric invariants are preserved by the literal
replacement of whole disks, and initial pieces remain covered by
the surviving original squares or doubled annuli. Source-only
before kernel checking. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped Classical ENNReal
namespace Caloric.Actual
open Set MeasureTheory
namespace JWGridSquare
variable {N:ℕ}

/-- The actual closed disk obstacle represented by a finite
configuration, in minimum-grid coordinates. -/
def obstacle (S:Finset (JWGridSquare N))(r:JWGridSquare N→ℝ):Set (Fin 2→ℝ):=
  ⋃P∈S,P.actualDisk (r P)

theorem obstacle_subset_cells (S:Finset (JWGridSquare N))(r:JWGridSquare N→ℝ)
    (hr:∀P∈S,r P<(P.unitSide:ℝ)/2):
    obstacle S r⊆⋃P∈S,P.cell:=by
  intro x hx
  obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
  obtain ⟨hp,hd⟩:=Set.mem_iUnion.mp hP
  exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨hp,
    actualDisk_subset_cell (hr P hp) hd⟩⟩

end JWGridSquare
open JWGridSquare

structure JWStoppingState (N k:ℕ)(O A:Finset (JWGridSquare N)) where
  active:Finset (JWGridSquare N)
  history:Finset (JWGridSquare N)
  radius:JWGridSquare N→ℝ
  history_allowed:history⊆A
  origin:∀P∈active,P∈O∨P∈history
  contains_original:∀P∈active,∃I∈O,I.cell⊆P.cell
  no_old_ancestor:∀P∈active,∀Q∈history,P.cell⊆Q.cell→P=Q
  annuli:∀P∈active,∀Q∈active,P≠Q→Disjoint (P.expanded k) Q.cell
  positive_radius:∀P∈active,0<radius P
  small_radius:∀P∈active,radius P<(P.unitSide:ℝ)/2
  cover:∀P∈O,∃R∈active,
    (P=R∨R∈history)∧P.closedSquare 0⊆R.closedSquare (2*k)

namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

def actualObstacle (C:JWStoppingState N k O A):Set (Fin 2→ℝ):=
  obstacle C.active C.radius

def allowedSquare (C:JWStoppingState N k O A)(Q:JWGridSquare N):Prop:=
  Q∈A∧(Q.level:ℕ)<N∧∀P∈C.history,¬Q.cell⊆P.cell

/-- Positive current mass is a genuine property of the actual
measure at this configuration, not assumed geometric occupancy. -/
def heavy (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))
    (M:ℝ)(Q:JWGridSquare N):Prop:=
  C.allowedSquare Q ∧ M*Q.side≤(μ Q.cell).toReal

theorem initial
    (r:JWGridSquare N→ℝ)
    (hAnn:∀P∈O,∀Q∈O,P≠Q→Disjoint (P.expanded k) Q.cell)
    (hR:∀P∈O,0<r P∧r P<(P.unitSide:ℝ)/2):
    Nonempty (JWStoppingState N k O A):=by
  refine ⟨{
    active := O
    history := ∅
    radius := r
    history_allowed := Finset.empty_subset _
    origin := fun _ h=>Or.inl h
    contains_original := fun P h=>⟨P,h,Subset.rfl⟩
    no_old_ancestor := by simp
    annuli := hAnn
    positive_radius := fun P hp=>(hR P hp).1
    small_radius := fun P hp=>(hR P hp).2
    cover := ?_ }⟩
  intro P hp
  exact ⟨P,hp,Or.inl rfl,closed_mono P (by omega)⟩

theorem no_ancestor (C:JWStoppingState N k O A)
    (hFine:∀P∈O,(P.level:ℕ)=N)
    {Q:JWGridSquare N}(hQ:C.allowedSquare Q):
    ∀P∈C.active,¬Q.cell⊆P.cell:=by
  apply candidate_no_ancestor_initial_or_history (H:=C.history)
    (fun P hp=>(C.origin P hp).imp (hFine P) id) hQ.2.1 hQ.2.2

theorem occupancy (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))
    (hSupport:μ C.actualObstacleᶜ=0)
    {Q:JWGridSquare N}(hQ:0<μ Q.cell):
    ∃x∈Q.cell,∃P∈C.active,x∈P.cell:=by
  by_contra H
  have hs:Q.cell⊆C.actualObstacleᶜ:=by
    intro x hx hxOb
    have hh:=obstacle_subset_cells C.active C.radius C.small_radius hxOb
    obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hh
    obtain ⟨hp,hxP⟩:=Set.mem_iUnion.mp hP
    exact H ⟨x,hx,P,hp,hxP⟩
  exact (not_lt_of_ge ((measure_mono hs).trans (le_of_eq hSupport))) hQ

theorem heavy_occupancy (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))
    (hSupport:μ C.actualObstacleᶜ=0)
    {M:ℝ}(hM:0<M){Q:JWGridSquare N}(hQ:C.heavy μ M Q):
    ∃x∈Q.cell,∃P∈C.active,x∈P.cell:=by
  apply C.occupancy μ hSupport
  have hPos:0<(μ Q.cell).toReal:=(mul_pos hM Q.side_pos).trans_le hQ.2
  by_contra H
  have hz:μ Q.cell=0:=le_antisymm (le_of_not_gt H) bot_le
  simp [hz] at hPos

/-- A single literal replacement operation. Radius is an explicit
input to this *local* construction (to be chosen using actual
capacity); the theorem proves all geometric invariants, not the
analytic comparison that determines the new harmonic measure. -/
def replace (C:JWStoppingState N k O A)
    (hFine:∀P∈O,(P.level:ℕ)=N)
    (Q:JWGridSquare N)(hQ:C.allowedSquare Q)
    (hx:∃x∈Q.cell,∃P∈C.active,x∈P.cell)
    (r:ℝ)(hr:0<r)(hrSmall:r<(Q.unitSide:ℝ)/2):
    JWStoppingState N k O A where
  active:=replacementCells C.active Q k
  history:=insert Q C.history
  radius:=Function.update C.radius Q r
  history_allowed:=by
    intro P hP
    rcases Finset.mem_insert.mp hP with rfl|hP
    · exact hQ.1
    · exact C.history_allowed hP
  origin:=by
    intro P hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact Or.inr (Finset.mem_insert_self _ _)
    · exact (C.origin P (survivors_subset C.active Q k hp)).imp id Finset.mem_insert_of_mem
  contains_original:=by
    intro P hp
    rcases Finset.mem_insert.mp hp with hPQ|hp
    · subst P
      obtain ⟨x,hxQ,S,hS,hxS⟩:=hx
      obtain ⟨I,hI,hIS⟩:=C.contains_original S hS
      refine ⟨I,hI,hIS.trans ?_⟩
      rcases cells_nested_or_disjoint S Q with h|h|h
      · exact h
      · exact (C.no_ancestor hFine hQ S hS h).elim
      · exact (Set.disjoint_left.mp h hxS hxQ).elim
    · exact C.contains_original P (survivors_subset C.active Q k hp)
  no_old_ancestor:=by
    intro P hp T ht hPT
    rcases Finset.mem_insert.mp hp with hPQ|hp
    · subst P
      rcases Finset.mem_insert.mp ht with hTQ|ht
      · exact hTQ.symm
      · exact (hQ.2.2 T ht hPT).elim
    · rcases Finset.mem_insert.mp ht with hTQ|ht
      · subst T
        exact ((Finset.mem_filter.mp hp).2
          (hPT.trans (cell_subset_expanded Q k))).elim
      · exact C.no_old_ancestor P (survivors_subset C.active Q k hp) T ht hPT
  annuli:=replacement_full_annuli C.annuli (C.no_ancestor hFine hQ) hx
  positive_radius:=by
    intro P hp
    rcases Finset.mem_insert.mp hp with hPQ|hp
    · subst P
      simpa using hr
    · have hne:P≠Q:=fun h=>survivor_not_selected C.active Q k (h ▸ hp)
      simpa [Function.update_of_ne hne] using
        C.positive_radius P (survivors_subset C.active Q k hp)
  small_radius:=by
    intro P hp
    rcases Finset.mem_insert.mp hp with hPQ|hp
    · subst P
      simpa using hrSmall
    · have hne:P≠Q:=fun h=>survivor_not_selected C.active Q k (h ▸ hp)
      simpa [Function.update_of_ne hne] using
        C.small_radius P (survivors_subset C.active Q k hp)
  cover:=replacement_preserves_original_cover C.annuli (C.no_ancestor hFine hQ) hx C.cover

theorem not_history (C:JWStoppingState N k O A)
    {Q:JWGridSquare N}(hQ:C.allowedSquare Q):Q∉C.history:=
  fun h=>hQ.2.2 Q h Subset.rfl

theorem replace_history_card (C:JWStoppingState N k O A)
    (hFine:∀P∈O,(P.level:ℕ)=N)
    (Q:JWGridSquare N)(hQ:C.allowedSquare Q)
    (hx:∃x∈Q.cell,∃P∈C.active,x∈P.cell)
    (r:ℝ)(hr:0<r)(hrSmall:r<(Q.unitSide:ℝ)/2):
    (C.replace hFine Q hQ hx r hr hrSmall).history.card=C.history.card+1:=by
  change (insert Q C.history).card=_
  exact Finset.card_insert_of_notMem (C.not_history hQ)

end JWStoppingState
#print axioms JWGridSquare.obstacle_subset_cells
#print axioms JWStoppingState.initial
#print axioms JWStoppingState.no_ancestor
#print axioms JWStoppingState.occupancy
#print axioms JWStoppingState.heavy_occupancy
#print axioms JWStoppingState.replace
#print axioms JWStoppingState.replace_history_card
end Caloric.Actual
