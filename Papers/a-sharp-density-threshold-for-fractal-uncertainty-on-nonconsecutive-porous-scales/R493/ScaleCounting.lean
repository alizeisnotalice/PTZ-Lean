import Mathlib
namespace R493
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

def laterInWindow (B : Finset ℕ) (i L : ℕ) : Finset ℕ :=
  B.filter (fun j => i < j ∧ j ≤ i+L)

def enoughInWindow (A B : Finset ℕ) (K L : ℕ) : Finset ℕ :=
  A.filter (fun i => K ≤ (laterInWindow B i L).card)

def badWindow (B : Finset ℕ) (K L : ℕ) : Finset ℕ :=
  B.filter (fun i => (laterInWindow B i L).card < K)

lemma badWindow_block_card (B : Finset ℕ) (K L q : ℕ) (hL : 0 < L) :
    ((badWindow B K L).filter (fun i => i/L=q)).card ≤ K := by
  let S := (badWindow B K L).filter (fun i => i/L=q)
  by_cases hS : S.Nonempty
  · let i := S.min' hS
    have hi := Finset.min'_mem S hS
    have hi' := (Finset.mem_filter.mp hi)
    have hbad := (Finset.mem_filter.mp hi'.1).2
    have hsub : S.erase i ⊆ laterInWindow B i L := by
      intro j hj
      have hj' := Finset.mem_erase.mp hj
      have hjS := Finset.mem_filter.mp hj'.2
      have hji : i ≤ j := Finset.min'_le S j hj'.2
      have hlt : i < j := lt_of_le_of_ne hji (Ne.symm hj'.1)
      have hidiv : i/L=q := hi'.2
      have hjdiv : j/L=q := hjS.2
      have hlow : q*L ≤ i := by
        rw [←hidiv]
        exact Nat.div_mul_le_self i L
      have hhigh : j < (q+1)*L := by
        apply (Nat.div_lt_iff_lt_mul hL).mp
        rw [hjdiv]
        omega
      have hjLe : j ≤ i+L := by
        rw [Nat.add_mul,one_mul] at hhigh
        omega
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjS.1).1,hlt,hjLe⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hi] at hc
    change (laterInWindow B i L).card < K at hbad
    change S.card ≤ K
    omega
  · have h0 : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change S.card ≤ K
    simp [h0]

/-- Exact ceiling block count, using (N−1)/L+1 for positive N. -/
theorem finiteWindow_count (A B : Finset ℕ) (N K L : ℕ)
    (hN : 0 < N) (hL : 0 < L) (hA : A⊆Finset.range N) (hB : B⊆Finset.range N) :
    A.card+B.card ≤ N+K*((N-1)/L+1)+(enoughInWindow A B K L).card := by
  let D := badWindow B K L
  have hD : D⊆B := by
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  let Q := (N-1)/L+1
  have hmaps : Set.MapsTo (fun i : ℕ => i/L) (↑D : Set ℕ) (↑(Finset.range Q) : Set ℕ) := by
    intro i hi
    have hiN := Finset.mem_range.mp (hB (hD hi))
    have hi' : i ≤ N-1 := by omega
    change i/L∈Finset.range Q
    rw [Finset.mem_range]
    dsimp [Q]
    have hdiv : i / L ≤ (N-1) / L := Nat.div_le_div_right hi'
    omega
  have hDb : D.card ≤ K*Q := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      (∑ q∈Finset.range Q,(D.filter (fun i => i/L=q)).card) ≤ ∑ _q∈Finset.range Q,K := Finset.sum_le_sum fun q _ => badWindow_block_card B K L q hL
      _ = K*Q := by simp [Nat.mul_comm]
  let G := B.filter (fun i => K ≤ (laterInWindow B i L).card)
  have hsplit : G∪D=B := by
    ext j
    simp only [G,D,badWindow,Finset.mem_union,Finset.mem_filter]
    by_cases h : K ≤ (laterInWindow B j L).card
    · simp [h]
    · have h' : (laterInWindow B j L).card < K := by omega
      simp [h']
  have hG : G⊆B := by
    intro j hj
    exact (Finset.mem_filter.mp hj).1
  have hunion : A∪G⊆Finset.range N :=
    Finset.union_subset hA (hG.trans hB)
  have hcap : A∩G⊆enoughInWindow A B K L := by
    intro j hj
    rcases Finset.mem_inter.mp hj with ⟨hjA,hjG⟩
    exact Finset.mem_filter.mpr ⟨hjA,(Finset.mem_filter.mp hjG).2⟩
  have hc1 := Finset.card_union_add_card_inter G D
  rw [hsplit] at hc1
  have hc2 := Finset.card_union_add_card_inter A G
  have hc3 := Finset.card_le_card hunion
  rw [Finset.card_range] at hc3
  have hc4 := Finset.card_le_card hcap
  change D.card ≤ K*((N-1)/L+1) at hDb
  omega

def separatedChain (B : Finset ℕ) (i m J : ℕ) : Prop :=
  ∃ u : List ℕ,u.length=J ∧ (∀ k∈u,k∈B ∧ i+m ≤ k) ∧
    u.Pairwise (fun a b => a+m ≤ b)

theorem separatedChain_of_count (B : Finset ℕ) (i m J : ℕ) (hm : 0 < m)
    (h : J*m ≤ (B.filter (fun j => i < j)).card) : separatedChain B i m J := by
  induction J generalizing i with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ J ih =>
    let P := B.filter (fun j => i < j)
    let S := B.filter (fun j => i+m ≤ j)
    let T := P.filter (fun j => j < i+m)
    have hT : T.card ≤ m-1 := by
      have hsub : T⊆Finset.Ico (i+1) (i+m) := by
        intro j hj
        have hmem := Finset.mem_filter.mp hj
        have hlt := (Finset.mem_filter.mp hmem.1).2
        exact Finset.mem_Ico.mpr ⟨by omega,hmem.2⟩
      have hh := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at hh
      omega
    have hsplit : S∪T=P := by
      ext j
      simp only [S,T,P,Finset.mem_union,Finset.mem_filter]
      by_cases hj : j∈B
      · simp [hj]
        omega
      · simp [hj]
    have hh := Finset.card_union_add_card_inter S T
    rw [hsplit] at hh
    change (J+1)*m ≤ P.card at h
    rw [Nat.add_mul,one_mul] at h
    have hSpos : 0 < S.card := by omega
    have hS := Finset.card_pos.mp hSpos
    let k := S.min' hS
    have hk := Finset.min'_mem S hS
    have hk' := Finset.mem_filter.mp hk
    have hsub : S.erase k⊆ B.filter (fun j=>k < j) := by
      intro j hj
      have hj' := Finset.mem_erase.mp hj
      have hhj := Finset.min'_le S j hj'.2
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj'.2).1,
        lt_of_le_of_ne hhj (Ne.symm hj'.1)⟩
    have htail := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hk] at htail
    have hnext : J*m ≤ (B.filter (fun j=>k < j)).card := by omega
    obtain ⟨u,huLen,huMem,huPair⟩ := ih k hnext
    refine ⟨k::u,by simp [huLen],?_,List.pairwise_cons.mpr ⟨fun j hj => (huMem j hj).2,huPair⟩⟩
    intro j hj
    rw [List.mem_cons] at hj
    rcases hj with rfl|hj
    · exact hk'
    · have hu := huMem j hj
      exact ⟨hu.1,by omega⟩

/-- Actual window index chain: all indices lie in B and in (i,i+L]. -/
theorem separatedChain_window (B : Finset ℕ) (i L m J : ℕ) (hm : 0 < m)
    (h : J*m ≤ (laterInWindow B i L).card) :
    ∃ u : List ℕ,u.length=J ∧ (∀ k∈u,k∈B ∧ i+m ≤ k ∧ k ≤ i+L) ∧
      u.Pairwise (fun a b => a+m ≤ b) := by
  let C := laterInWindow B i L
  have heq : C.filter (fun j=>i < j)=C := by
    ext j
    simp only [C,laterInWindow,Finset.mem_filter]
    tauto
  have h' : J*m ≤ (C.filter (fun j=>i < j)).card := by rw [heq]; exact h
  obtain ⟨u,hLen,hMem,hPair⟩ := separatedChain_of_count C i m J hm h'
  refine ⟨u,hLen,?_,hPair⟩
  intro k hk
  have hh := hMem k hk
  have hc := Finset.mem_filter.mp hh.1
  exact ⟨hc.1,hh.2,hc.2.2⟩

end R493
