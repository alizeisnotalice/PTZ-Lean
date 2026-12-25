import Gilbert.Network
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Network
variable {d : ℕ} (G : Network d)
def delta (j : Fin G.n) : Space d →₀ ℝ := Finsupp.single (G.head j) 1 - Finsupp.single (G.tail j) 1
def divergence (w : Fin G.n → ℝ) : Space d →₀ ℝ := ∑ j, w j • G.delta j

lemma original_divergence : G.divergence G.mass = G.boundary := by
  classical
  unfold divergence boundary delta
  apply Finset.sum_congr rfl; intro j _
  simp only [smul_sub,Finsupp.smul_single,smul_eq_mul,mul_one]

lemma divergence_add (w u : Fin G.n → ℝ) :
    G.divergence (fun i => w i+u i) = G.divergence w + G.divergence u := by
  simp only [divergence,add_smul,Finset.sum_add_distrib]

lemma divergence_single (k : Fin G.n) :
    G.divergence (fun i => if k=i then (1:ℝ) else 0) = G.delta k := by
  classical
  simp only [divergence,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- Removing any nonzero nonnegative divergence-free circulation strictly
improves the transportation cost when p>0. No tree hypothesis is imposed. -/
theorem no_positive_circulation {p : ℝ} (hp : 0<p) (opt : G.IsOptimal p)
    (w : Fin G.n → ℝ) (wn : ∀ i,0≤w i) (zero : G.divergence w=0) (k : Fin G.n) : w k=0 := by
  classical
  by_contra hn
  have wk : 0<w k := lt_of_le_of_ne (wn k) (Ne.symm hn)
  let A := 1+∑ i, w i/G.mass i
  have hsum := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => div_nonneg (wn i) (G.positive i).le)
  have hA : 0<A := by dsimp only [A]; linarith
  have less (i : Fin G.n) : w i/A<G.mass i := by
    have h := Finset.single_le_sum (s:=Finset.univ) (fun j _ => div_nonneg (wn j) (G.positive j).le) (Finset.mem_univ i)
    have h' : w i/G.mass i < A := by dsimp only [A]; linarith
    apply (div_lt_iff₀ hA).mpr
    linarith [(div_lt_iff₀ (G.positive i)).mp h']
  let N : Network d := {G with mass := fun i => G.mass i - w i/A, positive := fun i => sub_pos.mpr (less i)}
  have eqB : N.boundary = G.boundary := by
    rw [←N.original_divergence,←G.original_divergence]
    change (∑ i, (G.mass i-w i/A) • G.delta i)= _
    simp only [sub_smul,Finset.sum_sub_distrib,div_eq_inv_mul,←smul_smul,←Finset.smul_sum]
    change G.divergence G.mass - A⁻¹ • G.divergence w = _
    rw [zero,smul_zero,sub_zero]
  have improve : N.cost p < G.cost p := by
    apply Finset.sum_lt_sum
    · intro i _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.rpow_le_rpow (N.positive i).le _ hp.le
      change G.mass i - w i/A ≤ G.mass i
      exact sub_le_self _ (div_nonneg (wn i) hA.le)
    · refine ⟨k,Finset.mem_univ _,?_⟩
      apply mul_lt_mul_of_pos_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr (G.loopless k).symm))
      apply Real.rpow_lt_rpow (N.positive k).le _ hp
      change G.mass k-w k/A<G.mass k
      linarith [div_pos wk hA]
  exact (not_lt_of_ge (opt N eqB)) improve

/-- Algebraic reachability: a nonnegative finite unit transport from z to x.
This is reflexive and closed under adjoining any one oriented edge. -/
def reachable (z x : Space d) : Prop := ∃ w : Fin G.n → ℝ,
  (∀ i,0≤w i) ∧ G.divergence w=Finsupp.single x 1-Finsupp.single z 1

lemma reachable_refl (z : Space d) : G.reachable z z := by
  refine ⟨fun _ => 0,fun _ => le_rfl,?_⟩
  simp [divergence]

lemma reachable_edge (z : Space d) (j : Fin G.n) (h : G.reachable z (G.tail j)) : G.reachable z (G.head j) := by
  classical
  obtain ⟨w,wn,div⟩ := h
  refine ⟨fun i => w i+(if j=i then 1 else 0),fun i => add_nonneg (wn i) (by split_ifs <;> norm_num),?_⟩
  rw [G.divergence_add,G.divergence_single,div]; unfold delta; abel

/-- No positive edge can point into the only source of an optimal network.
The cut is obtained from the nonnegative unit-transport reachability set. -/
theorem source_no_incoming {p : ℝ} (hp : 0<p) (opt : G.IsOptimal p) {z : Space d}
    (hz : G.IsOnlySource z) (k : Fin G.n) : G.head k ≠ z := by
  classical
  intro hk
  let φ (x : Space d) : ℝ := if G.reachable z x then 0 else 1
  have step (i : Fin G.n) : φ (G.head i) ≤ φ (G.tail i) := by
    by_cases h : G.reachable z (G.tail i)
    · simp [φ,h,G.reachable_edge z i h]
    · simp [φ,h]; split_ifs <;> norm_num
  have nonneg : 0 ≤ Finsupp.linearCombination ℝ φ G.boundary := by
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_nonneg; intro x _
    by_cases h : G.reachable z x
    · simp [φ,h]
    · have hx : x≠z := by rintro rfl; exact h (G.reachable_refl x)
      simpa [φ,h] using hz.2 x hx
  have reachtail : G.reachable z (G.tail k) := by
    by_contra H
    rw [G.test_boundary] at nonneg
    have bad : (∑ j, G.mass j*(φ (G.head j)-φ (G.tail j))) < ∑ _j:Fin G.n, (0:ℝ) := by
      apply Finset.sum_lt_sum
      · exact fun j _ => mul_nonpos_of_nonneg_of_nonpos (G.positive j).le (sub_nonpos.mpr (step j))
      · refine ⟨k,Finset.mem_univ _,?_⟩
        simp [φ,hk,G.reachable_refl z,H,G.positive k]
    simpa using not_lt_of_ge nonneg (by simpa only [Finset.sum_const_zero] using bad)
  obtain ⟨w,wn,div⟩ := reachtail
  let w' (i : Fin G.n) := w i + (if k=i then 1 else 0)
  have zdiv : G.divergence w'=0 := by
    dsimp only [w']; rw [G.divergence_add,G.divergence_single,div]; unfold delta; rw [hk]; abel
  have kill := G.no_positive_circulation hp opt w' (fun i => add_nonneg (wn i) (by split_ifs <;> norm_num)) zdiv k
  have eqp : w' k=w k+1 := by simp [w']
  linarith [wn k]
end GS.Network
