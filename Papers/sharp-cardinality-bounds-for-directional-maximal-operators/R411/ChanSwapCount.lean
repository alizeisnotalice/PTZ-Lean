import Mathlib
namespace R411
open Set Filter Metric
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def chanSwapFirst {H : Type} {N : ℕ} (x y : Fin N→H) (σ : Fin N→Bool) : Fin N→H :=
  fun j=>if σ j then y j else x j

def chanSwapSecond {H : Type} {N : ℕ} (x y : Fin N→H) (σ : Fin N→Bool) : Fin N→H :=
  fun j=>if σ j then x j else y j

def chanPoolPattern {H : Type} {N : ℕ} (x y : Fin N→H) (R : Finset H) :
    Finset (Fin N×Bool) :=
  Finset.univ.filter (fun p=> (if p.2 then y p.1 else x p.1)∈R)

def chanOccupied {N : ℕ} (P : Finset (Fin N×Bool)) : Finset (Fin N) :=
  Finset.univ.filter (fun j=>(j,false)∈P∨(j,true)∈P)

def chanSwapGood {N : ℕ} (P : Finset (Fin N×Bool)) (m : ℕ) : Finset (Fin N→Bool) :=
  Finset.univ.filter (fun σ=>(∀ j,(j,σ j)∉P)∧m≤(Finset.univ.filter (fun j=>(j,!σ j)∈P)).card)

lemma chanSwapGood_occupied {N m : ℕ} {P : Finset (Fin N×Bool)}
    {σ : Fin N→Bool} (h : σ∈chanSwapGood P m) :
    (Finset.univ.filter (fun j=>(j,!σ j)∈P))=chanOccupied P := by
  have hMiss := (Finset.mem_filter.mp h).2.1
  ext j
  simp only [chanOccupied,Finset.mem_filter,Finset.mem_univ,true_and]
  cases E : σ j <;> have HH := hMiss j <;> simp [E] at HH ⊢
  · intro h; exact False.elim (HH h)
  · intro h; exact False.elim (HH h)

/-- For a fixed pool intersection pattern, at least m bits are forced
if one sample misses and the other receives m hits. The exact number
of admissible swaps is at most 2^(N−m). -/
theorem chanSwapGood_count {N : ℕ} (P : Finset (Fin N×Bool)) (m : ℕ) :
    (chanSwapGood P m).card≤2^(N-m) := by
  let O := chanOccupied P
  let S := chanSwapGood P m
  by_cases hS : S.Nonempty
  · obtain ⟨σ,hσ⟩ := hS
    have hm : m≤O.card := by
      have H := (Finset.mem_filter.mp hσ).2.2
      rw [chanSwapGood_occupied hσ] at H
      exact H
    let U := Finset.univ\O
    let f (σ : Fin N→Bool) (j : U) := σ j.val
    have hInj : Set.InjOn f (S : Set (Fin N→Bool)) := by
      intro σ₁ h₁ σ₂ h₂ he
      funext j
      have h1 := (Finset.mem_filter.mp h₁).2.1 j
      have h2 := (Finset.mem_filter.mp h₂).2.1 j
      by_cases hj : j∈O
      · have HO := (Finset.mem_filter.mp hj).2
        cases A : σ₁ j <;> cases B : σ₂ j <;> simp [A,B] at h1 h2 ⊢
        · exact False.elim (HO.elim h1 h2)
        · exact False.elim (HO.elim h2 h1)
      · let j' : U := ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩
        exact congrFun he j'
    have H := Finset.card_le_card_of_injOn (t:=Finset.univ) (f:=f)
      (fun σ _=>Finset.mem_univ _) hInj
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at H
    have hU : U.card=N-O.card := by
      unfold U
      rw [Finset.card_sdiff (Finset.subset_univ O),Finset.card_univ,Fintype.card_fin]
    rw [hU] at H
    exact H.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left hm N))
  · change S.card≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- Exact swap involution on the two samples with the swap mask retained.
The counting proof can therefore transfer between un-swapped and
swapped pair events without any independence claim. -/
def chanSwapEquiv (H : Type) (N : ℕ) :
    ((Fin N→H)×(Fin N→H))×(Fin N→Bool) ≃
      ((Fin N→H)×(Fin N→H))×(Fin N→Bool) where
  toFun p := ((chanSwapFirst p.1.1 p.1.2 p.2,chanSwapSecond p.1.1 p.1.2 p.2),p.2)
  invFun p := ((chanSwapFirst p.1.1 p.1.2 p.2,chanSwapSecond p.1.1 p.1.2 p.2),p.2)
  left_inv := by intro p; rcases p with ⟨⟨x,y⟩,σ⟩; ext j <;> simp [chanSwapFirst,chanSwapSecond] <;> split_ifs <;> rfl
  right_inv := by intro p; rcases p with ⟨⟨x,y⟩,σ⟩; ext j <;> simp [chanSwapFirst,chanSwapSecond] <;> split_ifs <;> rfl

end
end R411
