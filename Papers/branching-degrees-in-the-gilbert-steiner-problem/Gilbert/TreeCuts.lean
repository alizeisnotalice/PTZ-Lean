import Gilbert.Conservation
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Network
variable {d : ℕ} (G : Network d)
def IncidenceInjective : Prop := ∀ w : Fin G.n → ℝ, G.divergence w=0 → ∀ i,w i=0

lemma divergence_sub (w u : Fin G.n → ℝ) :
    G.divergence (fun i => w i-u i) = G.divergence w-G.divergence u := by
  simp only [divergence,sub_smul,Finset.sum_sub_distrib]
lemma divergence_of_same (hj : G.IncidenceInjective) (w u : Fin G.n → ℝ)
    (h : G.divergence w=G.divergence u) : w=u := by
  funext i; exact sub_eq_zero.mp (hj (fun i => w i-u i) (by rw [G.divergence_sub,h,sub_self]) i)
lemma test_divergence (w : Fin G.n → ℝ) (φ : Space d → ℝ) :
    Finsupp.linearCombination ℝ φ (G.divergence w) =
    ∑ j,w j*(φ (G.head j)-φ (G.tail j)) := by
  simp only [divergence,delta,map_sum,map_smul,map_sub,Finsupp.linearCombination_single,smul_eq_mul,one_mul]

lemma reachable_sink {z x : Space d} (hz : G.IsOnlySource z) (hx : 0<G.boundary x) : G.reachable z x := by
  classical
  by_contra h
  let φ (y : Space d) : ℝ := if G.reachable z y then 0 else 1
  have pos : 0<Finsupp.linearCombination ℝ φ G.boundary := by
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_pos'
    · intro y _; by_cases h' : G.reachable z y
      · simp [φ,h']
      · have hz' : y≠z := fun e => h' (e ▸ G.reachable_refl z)
        simpa [φ,h'] using hz.2 y hz'
    · exact ⟨x,Finsupp.mem_support_iff.mpr hx.ne',by simpa [φ,h] using hx⟩
  rw [G.test_boundary] at pos
  apply (not_le.mpr pos)
  apply Finset.sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos (G.positive i).le
  apply sub_nonpos.mpr
  by_cases h' : G.reachable z (G.tail i)
  · simp [φ,h',G.reachable_edge z i h']
  · simp [φ,h']; split_ifs <;> norm_num

/-- Algebraic connected component after deleting edge k: every signed path is
allowed in the remaining graph; a path is represented by its real edge counts. -/
def cutSide (k : Fin G.n) (x : Space d) : Prop := ∃ w : Fin G.n → ℝ, w k=0 ∧
    G.divergence w=Finsupp.single x 1-Finsupp.single (G.head k) 1

lemma cut_head (k : Fin G.n) : G.cutSide k (G.head k) := by refine ⟨fun _ => 0,rfl,?_⟩; simp [divergence]
lemma not_cut_tail (inj : G.IncidenceInjective) (k : Fin G.n) : ¬G.cutSide k (G.tail k) := by
  classical
  rintro ⟨w,zero,div⟩
  let u (i : Fin G.n) : ℝ := if k=i then 1 else 0
  have h : G.divergence (fun i => w i+u i)=0 := by
    rw [G.divergence_add,div,G.divergence_single]; unfold delta; abel
  have := inj _ h k
  simp only [zero,u,if_true,zero_add,one_ne_zero] at this

lemma cut_cross {k j : Fin G.n} (hne : j≠k) : G.cutSide k (G.head j) ↔ G.cutSide k (G.tail j) := by
  classical
  let u (i : Fin G.n) : ℝ := if j=i then 1 else 0
  constructor
  · rintro ⟨w,zero,div⟩
    refine ⟨fun i => w i-u i,by simp [u,zero,hne],?_⟩
    rw [G.divergence_sub,div,G.divergence_single]; unfold delta; abel
  · rintro ⟨w,zero,div⟩
    refine ⟨fun i => w i+u i,by simp [u,zero,hne],?_⟩
    rw [G.divergence_add,div,G.divergence_single]; unfold delta; abel

/-- Any nonnegative unit transport on an incidence-independent network is
automatically integral. The two cut indicators differ by exactly its edge load. -/
theorem unit_integral (inj : G.IncidenceInjective) {z x : Space d} (w : Fin G.n → ℝ)
    (wn : ∀ i,0≤w i) (h : G.divergence w=Finsupp.single x 1-Finsupp.single z 1) :
    ∀ k,w k=0 ∨ w k=1 := by
  classical
  intro k
  let φ (y : Space d) : ℝ := if G.cutSide k y then 1 else 0
  have T := G.test_divergence w φ
  rw [h] at T
  simp only [map_sub,Finsupp.linearCombination_single,smul_eq_mul,one_mul] at T
  have other (j : Fin G.n) (hjk : j≠k) : w j*(φ (G.head j)-φ (G.tail j))=0 := by
    simp only [φ,G.cut_cross hjk,sub_self,mul_zero]
  rw [Finset.sum_eq_single k (fun j _ hjk => other _ hjk) (by simp)] at T
  have mass : φ x-φ z=w k := by simpa only [φ,if_pos (G.cut_head k),if_neg (G.not_cut_tail inj k),sub_zero,mul_one] using T
  by_cases X : G.cutSide k x <;> by_cases Z : G.cutSide k z <;> simp [φ,X,Z] at mass <;> rcases (wn k).lt_or_eq with wk|wk <;> simp_all <;> linarith
end GS.Network
