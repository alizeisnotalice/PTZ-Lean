import Caloric.ActualJWAncestors
/-! Actual local growth of the final stopped measure: no relatively
large active disk can occupy a neighboring coarse cell because its
protected annulus would contain the reference point in another
active square. Any occupied neighboring coarse cell therefore
strictly contains an active square and satisfies the stopped bound.
Source-only candidate. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set MeasureTheory
namespace JWStoppingState
open JWGridSquare
variable {N k:ℕ}{O:Finset (JWGridSquare N)}

theorem near_cell_stopped_bound
    (C:JWStoppingState N k O (allAncestors O))
    (μ:Measure (Fin 2→ℝ))(hSupp:μ C.actualObstacleᶜ=0)
    {M:ℝ}(hM:0<M)(hk:2≤k)(hStop:∀Q,¬C.heavy μ M Q)
    {P Q:JWGridSquare N}(hP:P∈C.active){x:Fin 2→ℝ}(hx:x∈P.cell)
    (hL:Q.level<P.level)
    (hNear:∀y∈Q.cell,∀i:Fin 2,|y i-x i|<2*(Q.unitSide:ℝ)):
    (μ Q.cell).toReal≤M*Q.side:=by
  by_cases hPos:0<μ Q.cell
  · obtain ⟨y,hyQ,R,hR,hyR⟩:=C.occupancy μ hSupp hPos
    have hRfine:Q.level<R.level:=by
      by_contra H
      have hLevel:R.level≤Q.level:=le_of_not_gt H
      have hS:Q.unitSide≤R.unitSide:=unitSide_antitone hLevel
      have hN:R≠P:=by
        intro h
        subst R
        exact (not_le_of_gt hL) hLevel
      have hInside:x∈R.expanded k:=by
        apply (mem_expanded_iff R k x).mpr
        intro i
        have hy:=(mem_expanded_iff R 0 y).mp hyR i
        have hdist:=abs_lt.mp (hNear y hyQ i)
        have hSr:0<(R.unitSide:ℝ):=by exact_mod_cast R.unitSide_pos
        have hSide:(Q.unitSide:ℝ)≤R.unitSide:=by exact_mod_cast hS
        have hK:(2:ℝ)≤k:=by exact_mod_cast hk
        have hh:2*(Q.unitSide:ℝ)≤(k:ℝ)*(R.unitSide:ℝ):=
          (mul_le_mul_of_nonneg_left hSide (by norm_num)).trans
            (mul_le_mul_of_nonneg_right hK hSr.le)
        unfold lower upper at hy ⊢
        push_cast at hy ⊢
        constructor <;> nlinarith [hy.1,hy.2,hdist.1,hdist.2]
      exact Set.disjoint_left.mp (C.annuli R hR P hP hN) hInside hx
    have hContain:R.cell⊆Q.cell:=by
      rcases fine_cell_inside_or_disjoint_expanded hRfine.le 0 with h|h
      · exact h
      · exact (Set.disjoint_left.mp h hyR hyQ).elim
    exact (C.stopped_strict_ancestor_mass_bound μ M hStop hR hContain hRfine).le
  · have hz:μ Q.cell=0:=le_antisymm (le_of_not_gt hPos) bot_le
    simp only [hz,ENNReal.toReal_zero]
    exact mul_nonneg hM.le Q.side_pos.le

end JWStoppingState
#print axioms JWStoppingState.near_cell_stopped_bound
end Caloric.Actual
