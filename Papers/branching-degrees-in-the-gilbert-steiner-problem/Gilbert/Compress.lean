import Gilbert.MinSupport
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Network
variable {d : ℕ} (G : Network d) (w : Fin G.n→ℝ)
abbrev PosIndex := {j : Fin G.n // 0<w j}
abbrev posEquiv := Fintype.equivFin (G.PosIndex w)
def originalIndex (j : Fin (Fintype.card (G.PosIndex w))) : Fin G.n := ((G.posEquiv w).symm j).val

def compress : Network d where
  n := Fintype.card (G.PosIndex w)
  tail j := G.tail (G.originalIndex w j)
  head j := G.head (G.originalIndex w j)
  mass j := w (G.originalIndex w j)
  positive j := ((G.posEquiv w).symm j).property
  loopless j := G.loopless _
  simple i j h := (G.posEquiv w).symm.injective (Subtype.ext (G.simple _ _ h))

lemma support_sum {E : Type*} [AddCommMonoid E] (f : Fin G.n→E) (zero : ∀ j,¬0<w j → f j=0) :
    ∑ i : Fin (Fintype.card (G.PosIndex w)),f (G.originalIndex w i)=∑ j,f j := by
  classical
  rw [show (∑ i : Fin (Fintype.card (G.PosIndex w)),f (G.originalIndex w i)) =
    ∑ i : G.PosIndex w,f i.val from (G.posEquiv w).symm.sum_comp (fun i => f i.val)]
  have h := Fintype.sum_subtype_add_sum_subtype (fun j => 0<w j) f
  have empty : (∑ i:{j : Fin G.n // ¬0<w j}, f i.val)=0 :=
    Finset.sum_eq_zero (fun i _ => zero _ i.property)
  rwa [empty,add_zero] at h

lemma compress_boundary (wn : ∀ j,0≤w j) : (G.compress w).boundary=G.divergence w := by
  rw [←(G.compress w).original_divergence]
  apply G.support_sum w (fun i => w i • G.delta i)
  intro j h
  rw [le_antisymm (le_of_not_gt h) (wn j),zero_smul]

lemma compress_cost {p : ℝ} (hp : 0<p) (wn : ∀ j,0≤w j) :
    (G.compress w).cost p=G.weightedCost p w := by
  apply G.support_sum w (fun i => w i^p*G.edgeLength i)
  intro j h; rw [le_antisymm (le_of_not_gt h) (wn j), Real.zero_rpow hp.ne',zero_mul]

def extendLoad (v : Fin (G.compress w).n→ℝ) (j : Fin G.n) : ℝ :=
  if h : 0<w j then v ((G.posEquiv w) ⟨j,h⟩) else 0

lemma extend_on (v : Fin (G.compress w).n→ℝ) (j : Fin (G.compress w).n) :
    G.extendLoad w v (G.originalIndex w j) = v j := by
  unfold extendLoad
  have h : 0<w (G.originalIndex w j) := ((G.posEquiv w).symm j).property
  rw [dif_pos h]
  change v ((G.posEquiv w) ((G.posEquiv w).symm j))=v j
  rw [Equiv.apply_symm_apply]

lemma extend_divergence (v : Fin (G.compress w).n→ℝ) :
    (G.compress w).divergence v=G.divergence (G.extendLoad w v) := by
  unfold divergence
  rw [←G.support_sum w (fun j=>G.extendLoad w v j • G.delta j)
    (fun j h => by simp [extendLoad,h])]
  simp only [G.extend_on]
  rfl

lemma compress_independent (indep : G.independentOn w) : (G.compress w).IncidenceInjective := by
  intro v hv j
  have z := indep (G.extendLoad w v) (fun i hi => by simp [extendLoad,hi]) ((G.extend_divergence w v).symm.trans hv) (G.originalIndex w j)
  rwa [G.extend_on] at z

/-- Cost-nonincreasing forest reduction for every competing finite network;
the output graph consists of real edges of the input with optimal nonnegative
loads and has exactly the same atomic divergence. -/
theorem exists_independent_network {p : ℝ} (hp : 0<p) (hp' : p<1) :
    ∃ H : Network d,H.boundary=G.boundary ∧ H.cost p≤G.cost p ∧ H.IncidenceInjective := by
  obtain ⟨w,wn,wb,minimal⟩ := G.exists_load_minimizer hp
  refine ⟨G.compress w,(G.compress_boundary w wn).trans wb,?_,G.compress_independent w (G.minimizer_independent hp hp' w wn wb minimal)⟩
  rw [G.compress_cost w hp wn,←G.weightedCost_mass p]
  exact minimal _ (fun j => (G.positive j).le) G.original_divergence
end GS.Network
