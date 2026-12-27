import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! Original Jones--Wolff stopping geometry: a finite-depth system of
actual planar dyadic squares. We measure coordinates in units of the
smallest side 2^-N; multiplication by this physical side restores
the normalized grid. Half-open ownership avoids duplicate border
mass, while the closed squares and actual Euclidean disks use the
same centers and lengths. Odd dilations have grid-aligned endpoints,
so a smaller square is either entirely in the expanded square or
disjoint from its half-open interior assignment. Actual finite
geometric prerequisite, not an assumed stopping theorem.
Source-only candidate. -/
noncomputable section
open scoped BigOperators
namespace Caloric.Actual
open Set Metric MeasureTheory

structure JWGridSquare (N:ℕ) where
  level:Fin (N+1)
  index:Fin 2→ℤ
  deriving DecidableEq

namespace JWGridSquare
variable {N:ℕ}

def unitSide (Q:JWGridSquare N):ℤ := (2:ℤ)^(N-(Q.level:ℕ))
def physicalMesh (N:ℕ):ℝ := ((2:ℝ)^N)⁻¹
def side (Q:JWGridSquare N):ℝ := (Q.unitSide:ℝ)*physicalMesh N

theorem unitSide_pos (Q:JWGridSquare N):0<Q.unitSide:=by
  unfold unitSide;positivity

theorem physicalMesh_pos (N:ℕ):0<physicalMesh N:=by unfold physicalMesh;positivity

theorem side_pos (Q:JWGridSquare N):0<Q.side:=mul_pos
  (by exact_mod_cast Q.unitSide_pos) (physicalMesh_pos _)

theorem unitSide_ratio {P Q:JWGridSquare N} (h:Q.level≤P.level):
    Q.unitSide=P.unitSide*(2:ℤ)^((P.level:ℕ)-(Q.level:ℕ)):=by
  unfold unitSide
  rw [←pow_add]
  congr
  omega

/-- Odd dilation factor 2k+1. The half-open grid ownership convention
is used for the finite stopping bookkeeping. -/
def expanded (Q:JWGridSquare N) (k:ℕ):Set (Fin 2→ℝ):=
  {x|∀ i, ((Q.index i-(k:ℤ))*Q.unitSide:ℤ)≤x i ∧
    x i<(((Q.index i+(k:ℤ)+1)*Q.unitSide:ℤ):ℝ)}

def cell (Q:JWGridSquare N):Set (Fin 2→ℝ):=Q.expanded 0

def closedSquare (Q:JWGridSquare N) (k:ℕ):Set (Fin 2→ℝ):=
  {x|∀i,((Q.index i-(k:ℤ))*Q.unitSide:ℤ)≤x i ∧
    x i≤(((Q.index i+(k:ℤ)+1)*Q.unitSide:ℤ):ℝ)}

def center (Q:JWGridSquare N):Fin 2→ℝ:=fun i=>((Q.index i:ℝ)+1/2)*(Q.unitSide:ℝ)

theorem cell_measurable (Q:JWGridSquare N):MeasurableSet Q.cell:=by
  have h:Q.cell=⋂i:Fin 2,{x:Fin 2→ℝ|((Q.index i)*Q.unitSide:ℤ)≤x i ∧
      x i<(((Q.index i+1)*Q.unitSide:ℤ):ℝ)}:=by
    ext x
    simp [cell,expanded]
  rw [h]
  exact MeasurableSet.iInter (fun i=>(measurableSet_le measurable_const (continuous_apply i).measurable).inter
    (measurableSet_lt (continuous_apply i).measurable measurable_const))

theorem expanded_measurable (Q:JWGridSquare N) (k:ℕ):MeasurableSet (Q.expanded k):=by
  have h:Q.expanded k=⋂i:Fin 2,{x:Fin 2→ℝ|((Q.index i-(k:ℤ))*Q.unitSide:ℤ)≤x i ∧
      x i<(((Q.index i+(k:ℤ)+1)*Q.unitSide:ℤ):ℝ)}:=by
    ext x
    simp [expanded]
  rw [h]
  exact MeasurableSet.iInter (fun i=>(measurableSet_le measurable_const (continuous_apply i).measurable).inter
    (measurableSet_lt (continuous_apply i).measurable measurable_const))

theorem cell_nonempty (Q:JWGridSquare N):Q.cell.Nonempty:=by
  refine ⟨Q.center,?_⟩
  intro i
  simp [cell,expanded,center]
  have h:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  push_cast
  constructor <;> nlinarith

theorem cell_subset_expanded (Q:JWGridSquare N) (k:ℕ):Q.cell⊆Q.expanded k:=by
  intro x hx i
  have h:=hx i
  have hk:0≤(k:ℝ):=by positivity
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  simp [cell,expanded] at h ⊢
  push_cast at h ⊢
  constructor <;> nlinarith [h.1,h.2,mul_nonneg hk hs.le]

/-- Actual dyadic grid classification at aligned odd dilations.
The proof compares endpoints after dividing by the smaller side:
all endpoints become integers, so there is no intermediate partial
overlap except along closed-square borders. -/
theorem fine_cell_inside_or_disjoint_expanded {P Q:JWGridSquare N}
    (h:Q.level≤P.level)(k:ℕ):
    P.cell⊆Q.expanded k ∨ Disjoint P.cell (Q.expanded k) := by
  let R:ℤ:=2^((P.level:ℕ)-(Q.level:ℕ))
  have hR:0<R:=by unfold R;positivity
  have hS:Q.unitSide=P.unitSide*R:=unitSide_ratio h
  by_cases H:∀i:Fin 2,
      (Q.index i-(k:ℤ))*R≤P.index i∧P.index i+1≤(Q.index i+(k:ℤ)+1)*R
  · left
    intro x hx i
    have hxi:=hx i
    have hInt:=H i
    have hs:0<(P.unitSide:ℝ):=by exact_mod_cast P.unitSide_pos
    have hlo:(((Q.index i-(k:ℤ))*R:ℤ):ℝ)≤P.index i:=by exact_mod_cast hInt.1
    have hhi:((P.index i+1:ℤ):ℝ)≤((Q.index i+(k:ℤ)+1)*R:ℤ):=by exact_mod_cast hInt.2
    simp [cell,expanded] at hxi ⊢
    rw [hS]
    push_cast at hlo hhi hxi ⊢
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hlo hs.le,hxi.1]
    · nlinarith [mul_le_mul_of_nonneg_right hhi hs.le,hxi.2]
  · right
    push_neg at H
    obtain ⟨i,hi⟩:=H
    apply Set.disjoint_left.mpr
    intro x hxP hxQ
    have hP:=hxP i
    have hQ:=hxQ i
    simp [cell,expanded] at hP hQ
    rw [hS] at hQ
    have hs:0<(P.unitSide:ℝ):=by exact_mod_cast P.unitSide_pos
    push_cast at hP hQ
    have hi' : P.index i<(Q.index i-(k:ℤ))*R ∨ (Q.index i+(k:ℤ)+1)*R<P.index i+1:=by omega
    rcases hi' with hlow | hhigh
    · have hZ:P.index i+1≤(Q.index i-(k:ℤ))*R:=by omega
      have hZ' : ((P.index i+1:ℤ):ℝ)≤((Q.index i-(k:ℤ))*R:ℤ):=by exact_mod_cast hZ
      push_cast at hZ'
      nlinarith [mul_le_mul_of_nonneg_right hZ' hs.le,hP.2,hQ.1]
    · have hZ:(Q.index i+(k:ℤ)+1)*R≤P.index i:=by omega
      have hZ' : (((Q.index i+(k:ℤ)+1)*R:ℤ):ℝ)≤P.index i:=by exact_mod_cast hZ
      push_cast at hZ'
      nlinarith [mul_le_mul_of_nonneg_right hZ' hs.le,hQ.2,hP.1]

theorem cells_nested_or_disjoint (P Q:JWGridSquare N):
    P.cell⊆Q.cell ∨ Q.cell⊆P.cell ∨ Disjoint P.cell Q.cell := by
  rcases le_total Q.level P.level with h|h
  · rcases fine_cell_inside_or_disjoint_expanded h 0 with hp|hd
    · exact Or.inl hp
    · exact Or.inr (Or.inr hd)
  · rcases fine_cell_inside_or_disjoint_expanded h 0 with hq|hd
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr hd.symm)

end JWGridSquare
#print axioms JWGridSquare.unitSide_ratio
#print axioms JWGridSquare.fine_cell_inside_or_disjoint_expanded
#print axioms JWGridSquare.cells_nested_or_disjoint
end Caloric.Actual
