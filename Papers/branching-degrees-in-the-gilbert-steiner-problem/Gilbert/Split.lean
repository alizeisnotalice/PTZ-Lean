import Gilbert.Variation
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace GS.Network
variable {d : ℕ} (G : Network d)

def fresh (w : Space d) : Prop := ∀ j, G.head j ≠ w ∧ G.tail j ≠ w

def moveOn {n : ℕ} (I : Finset (Fin n)) (v w : Space d) (j : Fin n) (x : Space d) : Space d :=
  if j ∈ I then movedPoint v w x else x

lemma collapse_move {n : ℕ} (I : Finset (Fin n)) (v w : Space d) (j : Fin n) (x : Space d) (h : x ≠ w) :
    movedPoint w v (moveOn I v w j x) = x := by
  classical
  by_cases hj : j ∈ I <;> by_cases hv : x = v <;> simp [moveOn,movedPoint,hj,hv,h]

def rewire (I : Finset (Fin G.n)) (v w : Space d) (hf : G.fresh w) : Network d where
  n := G.n
  tail j := moveOn I v w j (G.tail j)
  head j := moveOn I v w j (G.head j)
  mass := G.mass
  positive := G.positive
  loopless j eq := G.loopless j (by
    simpa only [collapse_move I v w j _ (hf j).1, collapse_move I v w j _ (hf j).2]
      using congrArg (movedPoint w v) eq)
  simple i j h := by
    apply G.simple i j
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      first | left; constructor <;> first | simpa only [collapse_move I v w _ _ (hf _).1, collapse_move I v w _ _ (hf _).2] using congrArg (movedPoint w v) h₁ | simpa only [collapse_move I v w _ _ (hf _).1, collapse_move I v w _ _ (hf _).2] using congrArg (movedPoint w v) h₂
            | right; constructor <;> first | simpa only [collapse_move I v w _ _ (hf _).1, collapse_move I v w _ _ (hf _).2] using congrArg (movedPoint w v) h₁ | simpa only [collapse_move I v w _ _ (hf _).1, collapse_move I v w _ _ (hf _).2] using congrArg (movedPoint w v) h₂

def deltaMove (v w : Space d) (r : ℝ) : Space d →₀ ℝ := Finsupp.single w r - Finsupp.single v r

private def deltaHom (v w : Space d) : ℝ →+ (Space d →₀ ℝ) := Finsupp.singleAddHom w - Finsupp.singleAddHom v

def selectedIn (I : Finset (Fin G.n)) (v : Space d) (j : Fin G.n) : ℝ := by
  classical exact if j ∈ I ∧ G.head j = v then G.mass j else 0

def selectedOut (I : Finset (Fin G.n)) (v : Space d) (j : Fin G.n) : ℝ := by
  classical exact if j ∈ I ∧ G.tail j = v then G.mass j else 0

def netIn (I : Finset (Fin G.n)) (v : Space d) : ℝ := ∑ j, (G.selectedIn I v j - G.selectedOut I v j)

lemma moved_single {n : ℕ} (I : Finset (Fin n)) (v w x : Space d) (j : Fin n) (m : ℝ) :
    Finsupp.single (moveOn I v w j x) m = Finsupp.single x m +
      deltaHom v w (if j ∈ I ∧ x = v then m else 0) := by
  classical
  by_cases h : j ∈ I <;> by_cases hx : x = v <;>
    simp [h,hx,moveOn,movedPoint,deltaHom,add_comm]

theorem rewire_boundary (I : Finset (Fin G.n)) (v w : Space d) (hf : G.fresh w) :
    (G.rewire I v w hf).boundary = G.boundary + deltaMove v w (G.netIn I v) := by
  classical
  change _ = G.boundary + deltaHom v w (G.netIn I v)
  simp only [boundary,rewire,moved_single,netIn,map_sum,map_sub,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; unfold selectedIn selectedOut; abel

def noEdge (s t : Space d) : Prop := ∀ j, ¬ (G.tail j = s ∧ G.head j = t ∨ G.tail j = t ∧ G.head j = s)

lemma noEdge_rewire (I : Finset (Fin G.n)) (v w : Space d) (hf : G.fresh w) :
    (G.rewire I v w hf).noEdge v w := by
  classical
  intro j h
  have collapse (x : Space d) (hx : x ≠ w) (he : moveOn I v w j x = v ∨ moveOn I v w j x = w) : x = v := by
    rw [← collapse_move I v w j x hx]
    rcases he with he|he <;> rw [he] <;> simp [movedPoint]
  rcases h with ⟨ht,hh⟩|⟨ht,hh⟩
  · exact G.loopless j ((collapse _ (hf j).2 (.inl ht)).trans (collapse _ (hf j).1 (.inr hh)).symm)
  · exact G.loopless j ((collapse _ (hf j).2 (.inr ht)).trans (collapse _ (hf j).1 (.inl hh)).symm)

def append (s t : Space d) (a : ℝ) (hst : s ≠ t) (ha : 0 < a) (he : G.noEdge s t) : Network d where
  n := G.n+1
  tail := Fin.cases s G.tail
  head := Fin.cases t G.head
  mass := Fin.cases a G.mass
  positive j := Fin.cases ha G.positive j
  loopless j := Fin.cases hst G.loopless j
  simple := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j
      simp only [Fin.cases_zero, Fin.cases_succ] at h
      exact False.elim (he j (by rcases h with ⟨a,b⟩|⟨a,b⟩; exact .inl ⟨a.symm,b.symm⟩; exact .inr ⟨b.symm,a.symm⟩))
    · rename_i i
      exact False.elim (he i h)
    · rename_i i j; exact congrArg Fin.succ (G.simple i j h)

lemma append_boundary (s t : Space d) (a : ℝ) (hst : s ≠ t) (ha : 0 < a) (he : G.noEdge s t) :
    (G.append s t a hst ha he).boundary = G.boundary + deltaMove s t a := by
  simp [boundary, append, Fin.sum_univ_succ, deltaMove, add_comm]; abel

lemma append_cost (s t : Space d) (a p : ℝ) (hst : s ≠ t) (ha : 0 < a) (he : G.noEdge s t) :
    (G.append s t a hst ha he).cost p = G.cost p + a ^ p * ‖t-s‖ := by
  simp [cost,append,Fin.sum_univ_succ,add_comm]
/-- Arbitrary incident subsets may be moved without changing the prescribed boundary:
positive or negative net flow needs an oppositely oriented edge; zero needs none. -/
theorem split_cost (I : Finset (Fin G.n)) (v w : Space d) (hf : G.fresh w) (hne : v ≠ w)
    (p : ℝ) (opt : G.IsOptimal p) :
    G.cost p ≤ (G.rewire I v w hf).cost p + |G.netIn I v| ^ p * ‖w-v‖ := by
  classical
  let H := G.rewire I v w hf
  let b := G.netIn I v
  have hb : H.boundary = G.boundary + deltaMove v w b := G.rewire_boundary I v w hf
  have he := G.noEdge_rewire I v w hf
  have he' : H.noEdge w v := by
    intro j h; exact he j h.symm
  change G.cost p ≤ H.cost p + |b|^p * ‖w-v‖
  rcases lt_trichotomy b 0 with hn|hz|hp
  · have hfin : (H.append v w (-b) hne (neg_pos.mpr hn) he).boundary = G.boundary := by
      rw [append_boundary, hb]; simp [deltaMove]; abel
    have h := opt _ hfin
    rwa [append_cost, ← abs_of_neg hn] at h
  · have hfin : H.boundary = G.boundary := by simpa [hz,deltaMove] using hb
    have hp' := mul_nonneg (Real.rpow_nonneg (abs_nonneg b) p) (norm_nonneg (w-v))
    exact (opt _ hfin).trans (le_add_of_nonneg_right hp')
  · have hfin : (H.append w v b hne.symm hp he').boundary = G.boundary := by
      rw [append_boundary, hb]; unfold deltaMove; abel
    have h := opt _ hfin
    rwa [append_cost, norm_sub_rev, ← abs_of_pos hp] at h

def splitBaseCost (I : Finset (Fin G.n)) (v w : Space d) (p : ℝ) : ℝ :=
  ∑ j, G.mass j ^ p * ‖moveOn I v w j (G.head j) - moveOn I v w j (G.tail j)‖

lemma splitBaseSelf (I : Finset (Fin G.n)) (v : Space d) (p : ℝ) :
    G.splitBaseCost I v v p = G.cost p := by
  classical
  have move0 (j : Fin G.n) (x : Space d) : moveOn I v v j x = x := by
    by_cases hj : j ∈ I <;> by_cases hx : x = v <;> simp [moveOn,movedPoint,hj,hx]
  simp only [splitBaseCost,cost,move0]

/-- All nearby positive displacements along a nonzero direction avoid the pre-existing
finite graph (including the old vertex). -/
lemma fresh_ray (v u : Space d) (hu : u ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, G.fresh (v+t • u) ∧ v ≠ v+t • u := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  have neq : ∀ᶠ t : ℝ in 𝓝[>] 0, v ≠ v+t • u := by
    filter_upwards [ht] with t ht
    simpa [smul_eq_zero, hu] using ht.ne'
  have each (x : Space d) : ∀ᶠ t : ℝ in 𝓝[>] 0, x ≠ v+t • u := by
    by_cases hx : x = v
    · simpa [hx] using neq
    have hc : ContinuousAt (fun t : ℝ => v + t • u) 0 := by fun_prop
    have hm : (fun t : ℝ => v + t • u) 0 ≠ x := by simpa using (Ne.symm hx)
    exact ((hc.eventually_ne hm).filter_mono nhdsWithin_le_nhds).mono (fun _ h => Ne.symm h)
  filter_upwards [Filter.eventually_all.mpr (fun j => each (G.head j)),
    Filter.eventually_all.mpr (fun j => each (G.tail j)), neq] with t hh ht hn
  exact ⟨fun j => ⟨hh j,ht j⟩,hn⟩

end GS.Network
