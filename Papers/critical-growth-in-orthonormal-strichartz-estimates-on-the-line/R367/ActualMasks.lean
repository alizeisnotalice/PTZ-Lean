import R367.ActualDyadic
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 800000
open scoped Classical
universe u
variable {X : Type u} [MeasurableSpace X]
variable (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ] (T : X→ℝ)

def region (n i : ℕ) : Set X := T ⁻¹' cutCell μ n i
def pairSame (n : ℕ) : Set (X×X) := {z|cutLabel μ n (T z.1)=cutLabel μ n (T z.2)}
def pairSplit (n : ℕ) : Set (X×X) := pairSame μ T n \ pairSame μ T (n+1)
def pairNever : Set (X×X) := ⋂ n, pairSame μ T n

lemma region_measurable (hT : Measurable T) (n i : ℕ) : MeasurableSet (region μ T n i) :=
  (cell_measurable μ n i).preimage hT

lemma region_pairwise (n : ℕ) : Pairwise (fun i j => Disjoint (region μ T n i) (region μ T n j)) := by
  intro i j hij
  exact (cell_pairwise μ n hij).preimage T

lemma region_cover (n : ℕ) : (⋃ i∈range (2^n), region μ T n i) = univ := by
  ext x
  refine ⟨fun _=>trivial,fun _=>?_⟩
  exact mem_iUnion.2 ⟨cutLabel μ n (T x),mem_iUnion.2 ⟨mem_range.2 (label_lt μ n (T x)),rfl⟩⟩

lemma same_zero : pairSame μ T 0 = univ := by ext z; simp [pairSame,label_zero]

lemma same_antitone : Antitone (pairSame μ T) := by
  apply antitone_nat_of_succ_le
  intro n z hz
  have e := congrArg (· / 2) (show cutLabel μ (n+1) (T z.1)=cutLabel μ (n+1) (T z.2) from hz)
  simpa [pairSame,label_parent] using e

lemma same_eq_union (n : ℕ) :
    pairSame μ T n = ⋃ i∈range (2^n), region μ T n i ×ˢ region μ T n i := by
  ext z
  constructor
  · intro hz
    refine mem_iUnion.2 ⟨cutLabel μ n (T z.1),mem_iUnion.2 ⟨mem_range.2 (label_lt μ n (T z.1)),?_⟩⟩
    exact ⟨rfl,Eq.symm hz⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 hz
    obtain ⟨_,hm⟩ := mem_iUnion.1 hi
    exact hm.1.trans hm.2.symm

lemma same_measurable (hT : Measurable T) (n : ℕ) :
    MeasurableSet (pairSame μ T n) := by
  rw [same_eq_union]
  exact MeasurableSet.biUnion (range (2^n)).countable_toSet fun i _ => (region_measurable μ T hT n i).prod
    (region_measurable μ T hT n i)

lemma split_measurable (hT : Measurable T) (n : ℕ) :
    MeasurableSet (pairSplit μ T n) :=
  (same_measurable μ T hT n).diff (same_measurable μ T hT (n+1))

lemma split_pairwise : Pairwise (fun i j => Disjoint (pairSplit μ T i) (pairSplit μ T j)) := by
  intro i j hij
  apply Set.disjoint_left.2
  intro z hz1 hz2
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact hz1.2 (same_antitone μ T (by omega : i+1 ≤ j) hz2.1)
  · exact hz2.2 (same_antitone μ T (by omega : j+1 ≤ i) hz1.1)

lemma split_union (n : ℕ) :
    pairSplit μ T n = ⋃ i∈range (2^n),
      ((region μ T (n+1) (2*i) ×ˢ region μ T (n+1) (2*i+1)) ∪
       (region μ T (n+1) (2*i+1) ×ˢ region μ T (n+1) (2*i))) := by
  ext z
  let a := cutLabel μ n (T z.1)
  let b := cutLabel μ n (T z.2)
  let a' := cutLabel μ (n+1) (T z.1)
  let b' := cutLabel μ (n+1) (T z.2)
  have ha : a'/2 = a := label_parent μ n (T z.1)
  have hb : b'/2 = b := label_parent μ n (T z.2)
  change (a=b ∧ a'≠b') ↔ _
  constructor
  · rintro ⟨hab,hneq⟩
    refine mem_iUnion.2 ⟨a,mem_iUnion.2 ⟨mem_range.2 (label_lt μ n (T z.1)),?_⟩⟩
    change (a'=2*a ∧ b'=2*a+1) ∨ (a'=2*a+1 ∧ b'=2*a)
    omega
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.1 h
    obtain ⟨_,hm⟩ := mem_iUnion.1 hi
    change (a'=2*i ∧ b'=2*i+1) ∨ (a'=2*i+1 ∧ b'=2*i) at hm
    rcases hm with hm|hm <;> omega

lemma split_block_disjoint (n i : ℕ) :
    Disjoint (region μ T (n+1) (2*i) ×ˢ region μ T (n+1) (2*i+1))
      (region μ T (n+1) (2*i+1) ×ˢ region μ T (n+1) (2*i)) := by
  apply Set.disjoint_left.2
  intro z h1 h2
  exact Set.disjoint_left.1 (region_pairwise μ T (n+1) (show 2*i ≠ 2*i+1 by omega)) h1.1 h2.1

lemma split_blocks_pairwise (n : ℕ) :
    Pairwise (fun i j => Disjoint
      ((region μ T (n+1) (2*i) ×ˢ region μ T (n+1) (2*i+1)) ∪
       (region μ T (n+1) (2*i+1) ×ˢ region μ T (n+1) (2*i)))
      ((region μ T (n+1) (2*j) ×ˢ region μ T (n+1) (2*j+1)) ∪
       (region μ T (n+1) (2*j+1) ×ˢ region μ T (n+1) (2*j)))) := by
  intro i j hij
  apply Set.disjoint_left.2
  intro z hz1 hz2
  rcases hz1 with h1|h1 <;> rcases hz2 with h2|h2
  all_goals
    have h1' := h1.1
    have h2' := h2.1
    change cutLabel μ (n+1) (T z.1) = _ at h1' h2'
    omega

lemma complement_same_eq_union (m : ℕ) :
    (pairSame μ T m)ᶜ = ⋃ n∈range m, pairSplit μ T n := by
  induction m with
  | zero => simp [same_zero]
  | succ m ih =>
    have hsub := same_antitone μ T (show m ≤ m+1 from by omega)
    ext z
    constructor
    · intro hz
      by_cases hz' : z∈pairSame μ T m
      · exact mem_iUnion.2 ⟨m,mem_iUnion.2 ⟨mem_range.2 (by omega),⟨hz',hz⟩⟩⟩
      · have hz'' : z∈⋃ n∈range m,pairSplit μ T n := by rw [← ih]; exact hz'
        obtain ⟨n,hn⟩ := mem_iUnion.1 hz''
        obtain ⟨hnlt,hnmem⟩ := mem_iUnion.1 hn
        exact mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨mem_range.2 (by have := mem_range.1 hnlt; omega),hnmem⟩⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.1 h
      obtain ⟨hnlt,hnmem⟩ := mem_iUnion.1 hn
      have hnle : n+1 ≤ m+1 := by have := mem_range.1 hnlt; omega
      exact fun hz => hnmem.2 (same_antitone μ T hnle hz)

lemma same_eq_never_or_split (m : ℕ) :
    pairSame μ T m = pairNever μ T ∪ ⋃ k : ℕ, pairSplit μ T (m+k) := by
  ext z
  constructor
  · intro hz
    by_cases h : z∈pairNever μ T
    · exact Or.inl h
    · right
      have hex : ∃ k:ℕ, z∉pairSame μ T (m+k+1) := by
        have h' : ∃ j:ℕ,z∉pairSame μ T j := by simpa [pairNever,not_forall] using h
        obtain ⟨j,hj⟩ := h'
        exact ⟨j,fun hh=>hj (same_antitone μ T (show j ≤ m+j+1 from by omega) hh)⟩
      refine mem_iUnion.2 ⟨Nat.find hex,?_,Nat.find_spec hex⟩
      cases hfind : Nat.find hex with
      | zero => simpa using hz
      | succ k =>
        have hh : k < Nat.find hex := by rw [hfind]; omega
        have hmin := Nat.find_min hex hh
        exact not_not.mp (by simpa [Nat.succ_eq_add_one,add_assoc] using hmin)
  · rintro (hz|hz)
    · exact mem_iInter.1 hz m
    · obtain ⟨k,hk⟩ := mem_iUnion.1 hz
      exact same_antitone μ T (Nat.le_add_right m k) hk.1

end
end R367
