import Caloric.ActualJWStoppingRun
import Mathlib.Algebra.Order.Floor.Ring
/-! Literal dyadic ancestors, finite candidate family, and the
history-exclusion fact needed to use the stopped mass bound at
all coarser scales. Source-only before kernel checking. -/
noncomputable section
open scoped Classical
namespace Caloric.Actual
open Set MeasureTheory
namespace JWGridSquare
variable {N:ℕ}

/-- The exact level-l ancestor of a square in minimum-mesh units. -/
def ancestorAt (P:JWGridSquare N)(l:Fin (N+1)):JWGridSquare N where
  level:=l
  index:=fun i=>P.index i / (2:ℤ)^((P.level:ℕ)-(l:ℕ))

theorem ancestorAt_contains (P:JWGridSquare N)(l:Fin (N+1))(hl:l≤P.level):
    P.cell⊆(P.ancestorAt l).cell:=by
  let R:ℤ:=2^((P.level:ℕ)-(l:ℕ))
  have hR:0<R:=by unfold R;positivity
  have hs:(ancestorAt P l).unitSide=P.unitSide*R:=unitSide_ratio hl
  apply expanded_subset_of_endpoints
  intro i
  have hmod0:0≤P.index i % R :=Int.emod_nonneg _ hR.ne'
  have hmodR:P.index i % R<R:=Int.emod_lt_of_pos _ hR
  have hdiv:=Int.ediv_mul_add_emod (P.index i) R
  have hLo:P.index i/R*R≤P.index i:=by omega
  have hHi:P.index i+1≤(P.index i/R+1)*R:=by
    rw [add_mul,one_mul]
    omega
  have hLo':((P.index i/R*R:ℤ):ℝ)≤P.index i:=by exact_mod_cast hLo
  have hHi':((P.index i+1:ℤ):ℝ)≤((P.index i/R+1)*R:ℤ):=by exact_mod_cast hHi
  have hS:0<(P.unitSide:ℝ):=by exact_mod_cast P.unitSide_pos
  have hLoM:=mul_le_mul_of_nonneg_right hLo' hS.le
  have hHiM:=mul_le_mul_of_nonneg_right hHi' hS.le
  unfold lower upper
  rw [hs]
  change (((P.index i/R:ℤ):ℝ)-(0:ℝ))*((P.unitSide*R:ℤ):ℝ)≤_∧_
  simp only [ancestorAt]
  push_cast at hLoM hHiM ⊢
  constructor <;> nlinarith

theorem same_level_cells_eq_of_subset {P Q:JWGridSquare N}
    (hl:P.level=Q.level)(h:P.cell⊆Q.cell):P=Q:=by
  have hs:P.unitSide=Q.unitSide:=by simp [unitSide,hl]
  have hsPos:0<(Q.unitSide:ℝ):=by exact_mod_cast unitSide_pos Q
  have hidx:P.index=Q.index:=by
    funext i
    have hh:=expanded_endpoint_inclusion h i
    unfold lower upper at hh
    rw [hs] at hh
    push_cast at hh
    have ha:((Q.index i:ℝ)+1)*(Q.unitSide:ℝ)≤
        ((P.index i:ℝ)+1)*(Q.unitSide:ℝ):=by
      nlinarith [hh.1]
    have hb:(P.index i:ℝ)=(Q.index i:ℝ):=by
      apply le_antisymm
      · have ht:= le_of_mul_le_mul_right hh.2 hsPos
        linarith
      · have ht:= le_of_mul_le_mul_right hh.1 hsPos
        linarith
    exact_mod_cast hb
  cases P
  cases Q
  simp_all

theorem ancestorAt_unique {P Q:JWGridSquare N}(h:P.cell⊆Q.cell):
    P.ancestorAt Q.level=Q:=by
  have hl:=level_le_of_cell_subset h
  have hP:=ancestorAt_contains P Q.level hl
  rcases cells_nested_or_disjoint (P.ancestorAt Q.level) Q with hs|hs|hd
  · exact same_level_cells_eq_of_subset (P:=P.ancestorAt Q.level) (Q:=Q) rfl hs
  · exact (same_level_cells_eq_of_subset (P:=Q) (Q:=P.ancestorAt Q.level) rfl hs).symm
  · obtain ⟨x,hx⟩:=cell_nonempty P
    exact (Set.disjoint_left.mp hd (hP hx) (h hx)).elim

/-- Every candidate containing an initial square is among this
finite family, irrespective of the physical support location. -/
def allAncestors (O:Finset (JWGridSquare N)):Finset (JWGridSquare N):=
  (O.product (Finset.univ:Finset (Fin (N+1)))).image
    (fun P=>P.1.ancestorAt P.2)

theorem mem_allAncestors_of_contains {O:Finset (JWGridSquare N)}{P Q:JWGridSquare N}
    (hp:P∈O)(h:P.cell⊆Q.cell):Q∈allAncestors O:=by
  apply Finset.mem_image.mpr
  exact ⟨(P,Q.level),Finset.mem_product.mpr ⟨hp,Finset.mem_univ _⟩,
    ancestorAt_unique h⟩

end JWGridSquare
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O:Finset (JWGridSquare N)}

/-- Every true strict ancestor of a surviving active ownership
cell is an admissible candidate in the finite family and is not
forbidden by any earlier step. This is the original Special Rule 1
argument at the stopped configuration. -/
theorem strict_ancestor_allowed
    (C:JWStoppingState N k O (allAncestors O))
    {P Q:JWGridSquare N}(hP:P∈C.active)
    (h:P.cell⊆Q.cell)(hl:Q.level<P.level):
    C.allowedSquare Q:=by
  obtain ⟨I,hI,hIP⟩:=C.contains_original P hP
  refine ⟨mem_allAncestors_of_contains hI (hIP.trans h),?_ ,?_⟩
  · have hPmax:(P.level:ℕ)≤N:=by omega
    omega
  · intro T hT hQT
    have he:=C.no_old_ancestor P hP T hT (h.trans hQT)
    subst T
    have hLev:=level_le_of_cell_subset hQT
    exact (not_le_of_gt hl) hLev

theorem stopped_strict_ancestor_mass_bound
    (C:JWStoppingState N k O (allAncestors O))
    (μ:Measure (Fin 2→ℝ))(M:ℝ)(hStop:∀Q,¬C.heavy μ M Q)
    {P Q:JWGridSquare N}(hp:P∈C.active)
    (h:P.cell⊆Q.cell)(hl:Q.level<P.level):
    (μ Q.cell).toReal<M*Q.side:=
  actual_stopped_candidate_upper C μ M hStop (C.strict_ancestor_allowed hp h hl)

end JWStoppingState
#print axioms JWGridSquare.ancestorAt_contains
#print axioms JWGridSquare.ancestorAt_unique
#print axioms JWGridSquare.mem_allAncestors_of_contains
#print axioms JWStoppingState.strict_ancestor_allowed
#print axioms JWStoppingState.stopped_strict_ancestor_mass_bound
end Caloric.Actual
