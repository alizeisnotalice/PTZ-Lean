import Caloric.ActualJWStoppingState
import Mathlib.Data.Finset.Max

/-! A true finite sequence of the original Jones--Wolff Step I--III
operations at the minimum grid resolution, for an explicit mass
functional and an explicit local radius rule. Termination follows
from the literal increasing set of examined squares, not an
assumption of successful stopping. Applicability to harmonic measure
requires the separately proved actual local analytic replacement
and its capacity-chosen radius. Source-only. -/
noncomputable section
open scoped Classical
namespace Caloric.Actual
open Set MeasureTheory
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

def largestHeavy (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))
    (M:ℝ)(Q:JWGridSquare N):Prop:=
  C.heavy μ M Q ∧ ∀P,C.heavy μ M P→Q.level≤P.level

theorem exists_largest_heavy (C:JWStoppingState N k O A)
    (μ:Measure (Fin 2→ℝ))(M:ℝ)(h:∃Q,C.heavy μ M Q):
    ∃Q,C.largestHeavy μ M Q:=by
  classical
  let S:=A.filter (C.heavy μ M)
  have hS:S.Nonempty:=by
    obtain ⟨Q,hQ⟩:=h
    exact ⟨Q,Finset.mem_filter.mpr ⟨hQ.1.1,hQ⟩⟩
  obtain ⟨Q,hQ,hMin⟩:=Finset.exists_min_image S (fun P=>P.level) hS
  refine ⟨Q,(Finset.mem_filter.mp hQ).2,?_⟩
  intro P hP
  exact hMin P (Finset.mem_filter.mpr ⟨hP.1.1,hP⟩)

/-- A transition is exactly a largest-heavy choice and the actual
literal replacement state (including its radius update). -/
def actualStep
    (ν:JWStoppingState N k O A→Measure (Fin 2→ℝ))
    (R:JWStoppingState N k O A→JWGridSquare N→ℝ)
    (M:ℝ)(hFine:∀P∈O,(P.level:ℕ)=N)
    (C D:JWStoppingState N k O A):Prop:=
  ∃(Q:JWGridSquare N)(hQ:C.largestHeavy (ν C) M Q)
    (hx:∃x∈Q.cell,∃P∈C.active,x∈P.cell)
    (hr:0<R C Q)(hrSmall:R C Q<(Q.unitSide:ℝ)/2),
    D=C.replace hFine Q hQ.1.1 hx (R C Q) hr hrSmall

theorem actualStep_history_card {ν:JWStoppingState N k O A→Measure (Fin 2→ℝ)}
    {R:JWStoppingState N k O A→JWGridSquare N→ℝ}{M:ℝ}
    {hFine:∀P∈O,(P.level:ℕ)=N}{C D:JWStoppingState N k O A}
    (h:actualStep ν R M hFine C D):
    D.history.card=C.history.card+1:=by
  obtain ⟨Q,hQ,hx,hr,hs,rfl⟩:=h
  exact replace_history_card C hFine Q hQ.1.1 hx _ hr hs

theorem actualStep_budget_decreases {ν:JWStoppingState N k O A→Measure (Fin 2→ℝ)}
    {R:JWStoppingState N k O A→JWGridSquare N→ℝ}{M:ℝ}
    {hFine:∀P∈O,(P.level:ℕ)=N}{C D:JWStoppingState N k O A}
    (h:actualStep ν R M hFine C D):
    A.card-D.history.card<A.card-C.history.card:=by
  have hh:=actualStep_history_card h
  have hD:=Finset.card_le_card D.history_allowed
  omega

/-- No infinite loop: the process terminates at a configuration
with no admissible heavy square. The only analytic premises are
*local*: the actual current measure is supported on the represented
closed disks and the chosen replacement radius fits its square.
No mass estimate for terminal state is assumed. -/
theorem actual_finite_stopping
    (ν:JWStoppingState N k O A→Measure (Fin 2→ℝ))
    (R:JWStoppingState N k O A→JWGridSquare N→ℝ)
    {M:ℝ}(hM:0<M)
    (hFine:∀P∈O,(P.level:ℕ)=N)
    (hν:∀C,ν C C.actualObstacleᶜ=0)
    (hR:∀C Q,C.largestHeavy (ν C) M Q→
      0<R C Q∧R C Q<(Q.unitSide:ℝ)/2)
    (C:JWStoppingState N k O A):
    ∃ D,Relation.ReflTransGen (actualStep ν R M hFine) C D∧
      ∀Q,¬D.heavy (ν D) M Q:=by
  classical
  generalize he:A.card-C.history.card=m
  induction m using Nat.strong_induction_on generalizing C with
  | ind m ih =>
    by_cases H:∃Q,C.heavy (ν C) M Q
    · obtain ⟨Q,hQ⟩:=exists_largest_heavy C (ν C) M H
      obtain ⟨hr,hs⟩:=hR C Q hQ
      have hx:=C.heavy_occupancy (ν C) (hν C) hM hQ.1
      let D:=C.replace hFine Q hQ.1.1 hx (R C Q) hr hs
      have hStep:actualStep ν R M hFine C D:=⟨Q,hQ,hx,hr,hs,rfl⟩
      have hDec:=actualStep_budget_decreases hStep
      rw [he] at hDec
      obtain ⟨E,hRun,hStop⟩:=ih _ hDec D rfl
      exact ⟨E,(Relation.ReflTransGen.single hStep).trans hRun,hStop⟩
    · push_neg at H
      exact ⟨C,Relation.ReflTransGen.refl,H⟩

/-- In a stopped configuration every candidate square has the
claimed upper linear mass bound. This direct consequence keeps
the history exclusion explicit for the subsequent ball covering. -/
theorem actual_stopped_candidate_upper
    (C:JWStoppingState N k O A)(μ:Measure (Fin 2→ℝ))(M:ℝ)
    (hStop:∀Q,¬C.heavy μ M Q)
    {Q:JWGridSquare N}(hQ:C.allowedSquare Q):
    (μ Q.cell).toReal<M*Q.side:=by
  by_contra H
  exact hStop Q ⟨hQ,le_of_not_gt H⟩

end JWStoppingState
#print axioms JWStoppingState.exists_largest_heavy
#print axioms JWStoppingState.actualStep_history_card
#print axioms JWStoppingState.actualStep_budget_decreases
#print axioms JWStoppingState.actual_finite_stopping
#print axioms JWStoppingState.actual_stopped_candidate_upper
end Caloric.Actual
