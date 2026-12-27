import Caloric.ActualJWGridStopGeometry
/-! Exact rectangle geometry for retained annuli and the doubled
annulus covering of all original compact pieces after finitely many
modifications. Source-only candidate. -/
noncomputable section
open scoped Classical
namespace Caloric.Actual
open Set
namespace JWGridSquare
variable {N:ℕ}

def lower (Q:JWGridSquare N)(k:ℕ)(i:Fin 2):ℝ:=
  ((Q.index i:ℝ)-(k:ℝ))*(Q.unitSide:ℝ)

def upper (Q:JWGridSquare N)(k:ℕ)(i:Fin 2):ℝ:=
  ((Q.index i:ℝ)+(k:ℝ)+1)*(Q.unitSide:ℝ)

theorem mem_expanded_iff (Q:JWGridSquare N)(k:ℕ)(x:Fin 2→ℝ):
    x∈Q.expanded k↔∀i,Q.lower k i≤x i∧x i<Q.upper k i:=by
  unfold expanded lower upper
  push_cast
  rfl

theorem mem_closedSquare_iff (Q:JWGridSquare N)(k:ℕ)(x:Fin 2→ℝ):
    x∈Q.closedSquare k↔∀i,Q.lower k i≤x i∧x i≤Q.upper k i:=by
  unfold closedSquare lower upper
  push_cast
  rfl

theorem lower_lt_upper (Q:JWGridSquare N)(k:ℕ)(i:Fin 2):
    Q.lower k i<Q.upper k i:=by
  unfold lower upper
  apply mul_lt_mul_of_pos_right _ (by exact_mod_cast Q.unitSide_pos)
  have hk:0≤(k:ℝ):=by positivity
  linarith

theorem lower_mem_expanded (Q:JWGridSquare N)(k:ℕ):
    (fun i=>Q.lower k i)∈Q.expanded k:=
  (mem_expanded_iff Q k _).mpr (fun i=>⟨le_rfl,lower_lt_upper Q k i⟩)

theorem expanded_endpoint_inclusion {P Q:JWGridSquare N}{a b:ℕ}
    (h:P.expanded a⊆Q.expanded b):
    ∀i,Q.lower b i≤P.lower a i∧P.upper a i≤Q.upper b i:=by
  intro i
  refine ⟨((mem_expanded_iff Q b _).mp (h (lower_mem_expanded P a)) i).1,?_⟩
  by_contra H
  have hbad:Q.upper b i<P.upper a i:=lt_of_not_ge H
  let x:Fin 2→ℝ:=Function.update (fun j=>P.lower a j) i
      (max (P.lower a i) (Q.upper b i))
  have hP:x∈P.expanded a:=by
    apply (mem_expanded_iff P a x).mpr
    intro j
    by_cases hj:j=i
    · subst j
      simp only [x,Function.update_self]
      exact ⟨le_max_left _ _,max_lt (lower_lt_upper P a i) hbad⟩
    · simp only [x,Function.update_of_ne hj]
      exact ⟨le_rfl,lower_lt_upper P a j⟩
  have ht:=((mem_expanded_iff Q b x).mp (h hP) i).2
  simp only [x,Function.update_self] at ht
  exact (not_lt_of_ge (le_max_right _ _)) ht

theorem expanded_subset_of_endpoints {P Q:JWGridSquare N}{a b:ℕ}
    (h:∀i,Q.lower b i≤P.lower a i∧P.upper a i≤Q.upper b i):
    P.expanded a⊆Q.expanded b:=by
  intro x hx
  apply (mem_expanded_iff Q b x).mpr
  intro i
  have hi:=(mem_expanded_iff P a x).mp hx i
  exact ⟨(h i).1.trans hi.1,hi.2.trans_le (h i).2⟩

theorem closed_subset_of_endpoints {P Q:JWGridSquare N}{a b:ℕ}
    (h:∀i,Q.lower b i≤P.lower a i∧P.upper a i≤Q.upper b i):
    P.closedSquare a⊆Q.closedSquare b:=by
  intro x hx
  apply (mem_closedSquare_iff Q b x).mpr
  intro i
  have hi:=(mem_closedSquare_iff P a x).mp hx i
  exact ⟨(h i).1.trans hi.1,hi.2.trans (h i).2⟩

theorem expanded_subset_closed (Q:JWGridSquare N)(k:ℕ):
    Q.expanded k⊆Q.closedSquare k:=by
  intro x hx
  apply (mem_closedSquare_iff Q k x).mpr
  intro i
  exact ⟨((mem_expanded_iff Q k x).mp hx i).1,
    ((mem_expanded_iff Q k x).mp hx i).2.le⟩

theorem closed_mono (Q:JWGridSquare N){a b:ℕ}(h:a≤b):
    Q.closedSquare a⊆Q.closedSquare b:=by
  apply closed_subset_of_endpoints
  intro i
  have hh:(a:ℝ)≤b:=by exact_mod_cast h
  have hS:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  unfold lower upper
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith) hS.le
  · exact mul_le_mul_of_nonneg_right (by linarith) hS.le

/-- Separation is *equivalent* to disjoint half-open boxes even
at a touching grid face, by choosing the max of the two lower
endpoints in each coordinate if no separated coordinate exists. -/
theorem separatedBy_of_disjoint {P Q:JWGridSquare N}{k:ℕ}
    (h:Disjoint (P.expanded k) Q.cell):P.separatedBy Q k:=by
  by_contra H
  unfold separatedBy at H
  push_neg at H
  let x:Fin 2→ℝ:=fun i=>max (P.lower k i) (Q.lower 0 i)
  have hCross:∀i,P.lower k i<Q.upper 0 i∧Q.lower 0 i<P.upper k i:=by
    intro i
    have hi:=H i
    have hs:0<(P.unitSide:ℝ):=by exact_mod_cast P.unitSide_pos
    have hs':0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
    have h₁:= (le_abs_self (P.center i-Q.center i)).trans_lt hi
    have h₂:= (neg_le_abs (P.center i-Q.center i)).trans_lt hi
    unfold center at h₁ h₂
    unfold lower upper
    push_cast
    constructor <;> linarith
  have hp:x∈P.expanded k:=by
    apply (mem_expanded_iff P k x).mpr
    intro i
    exact ⟨le_max_left _ _,max_lt (lower_lt_upper P k i) (hCross i).2⟩
  have hq:x∈Q.cell:=by
    apply (mem_expanded_iff Q 0 x).mpr
    intro i
    exact ⟨le_max_right _ _,max_lt (hCross i).1 (lower_lt_upper Q 0 i)⟩
  exact Set.disjoint_left.mp h hp hq

/-- If a new square at least twice as large deletes an old one,
its doubled annulus contains the entire old doubled annulus.
This yields the chain covering in the original stopping proof
without invoking the geometric-series argument informally. -/
theorem doubled_cover_of_deleted {P Q:JWGridSquare N}{k:ℕ}
    (h:P.cell⊆Q.expanded k)
    (hs:2*P.unitSide≤Q.unitSide):
    P.closedSquare (2*k)⊆Q.closedSquare (2*k):=by
  apply closed_subset_of_endpoints
  intro i
  have hh:=expanded_endpoint_inclusion h i
  have hs':2*(P.unitSide:ℝ)≤(Q.unitSide:ℝ):=by exact_mod_cast hs
  have hK:0≤(k:ℝ):=by positivity
  have hM:=mul_le_mul_of_nonneg_left hs' hK
  unfold lower upper at hh ⊢
  push_cast at hh ⊢
  constructor <;> nlinarith [hh.1,hh.2]

theorem strict_level_double_side {P Q:JWGridSquare N}(h:Q.level<P.level):
    2*P.unitSide≤Q.unitSide:=by
  rw [unitSide_ratio h.le,mul_comm (2:ℤ)]
  apply mul_le_mul_of_nonneg_left _ P.unitSide_pos.le
  have hd:1≤(P.level:ℕ)-(Q.level:ℕ):=by omega
  exact (by simpa using pow_le_pow_right₀ (by norm_num:(1:ℤ)≤2) hd)

end JWGridSquare
#print axioms JWGridSquare.expanded_endpoint_inclusion
#print axioms JWGridSquare.closed_subset_of_endpoints
#print axioms JWGridSquare.separatedBy_of_disjoint
#print axioms JWGridSquare.doubled_cover_of_deleted
#print axioms JWGridSquare.strict_level_double_side
end Caloric.Actual
