import R493.ScaleCounting
import R493.PaperStatement
namespace R493
open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem finiteWindow_density (A B : Finset ℕ) (N K L : ℕ) (η a b : ℝ)
    (hN : 0 < N) (hL : 0 < L) (hη : 0 < η)
    (hA : A ⊆ Finset.range N) (hB : B ⊆ Finset.range N)
    (ha : a*N ≤ A.card) (hb : b*N ≤ B.card) (hηab : a+b-1=η)
    (h4L : (4:ℝ)*K ≤ η*L) (h4N : (4:ℝ)*K ≤ η*N) :
    η*N/2 ≤ (enoughInWindow A B K L).card := by
  have h := finiteWindow_count A B N K L hN hL hA hB
  have h' : (A.card:ℝ)+B.card ≤ (N:ℝ)+K*((((N-1)/L+1:ℕ):ℝ))+
      (enoughInWindow A B K L).card := by exact_mod_cast h
  have hdiv := Nat.div_mul_le_self (N-1) L
  have hdiv' : (((N-1)/L:ℕ):ℝ)*(L:ℝ) ≤ N := by
    have hh : ((N-1)/L)*L ≤ N := hdiv.trans (Nat.sub_le ..)
    exact_mod_cast hh
  have hq : (((N-1)/L:ℕ):ℝ) ≤ (N:ℝ)/L :=
    (le_div_iff₀ (by exact_mod_cast hL)).2 hdiv'
  have hKq : (K:ℝ)*((((N-1)/L+1:ℕ):ℝ)) ≤ η*N/2 := by
    push_cast
    have h1 : (K:ℝ)*(((N-1)/L:ℕ):ℝ) ≤ (K:ℝ)*(N/L) :=
      mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg K)
    have h2 : (K:ℝ)*(N/L) ≤ η*N/4 := by
      have hl : 0 < (L:ℝ) := by exact_mod_cast hL
      apply (le_div_iff₀ (by norm_num : 0 < (4:ℝ))).2
      have hKN := mul_le_mul_of_nonneg_right h4L (Nat.cast_nonneg N)
      have hd : (K:ℝ)*(N/L)*4=(4*K*N)/L := by ring
      rw [hd]
      exact (div_le_iff₀ hl).2 (by nlinarith)
    linarith
  have hab : a*N+b*N=η*N+N := by
    linear_combination (N:ℝ)*hηab
  linarith

lemma density_window_exists (K : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ L : ℕ,0 < L ∧ (4:ℝ)*K ≤ η*L := by
  refine ⟨⌈4*(K:ℝ)/η⌉₊+1,by omega,?_⟩
  have he := Nat.le_ceil (4*(K:ℝ)/η)
  have h := (div_le_iff₀ hη).1 he
  push_cast
  nlinarith

/-- Product of contractions with the same f and no change of input. -/
theorem finiteSurvival (M : ℕ→ℝ) (H : Finset ℕ) (N : ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hH : H ⊆ Finset.range N)
    (hM : ∀ i,0 ≤ M i) (hstep : ∀ i < N,M (i+1) ≤ M i)
    (hgood : ∀ i ∈ H,M (i+1) ≤ q*M i) :
    M N ≤ q^H.card*M 0 := by
  induction N generalizing H with
  | zero =>
    have hH' : H=∅ := by simpa using hH
    simp [hH']
  | succ n ih =>
    let G := H.erase n
    have hG : G ⊆ Finset.range n := by
      intro i hi
      obtain ⟨hne,hiH⟩ := Finset.mem_erase.mp hi
      have hin := Finset.mem_range.mp (hH hiH)
      exact Finset.mem_range.mpr (by omega)
    have hprev := ih G hG (fun i hi => hstep i (by omega))
      (fun i hi => hgood i (Finset.mem_erase.mp hi).2)
    by_cases hn : n ∈ H
    · have hcard : H.card=G.card+1 := by
        rw [show G.card=(H.erase n).card by rfl,Finset.card_erase_of_mem hn]
        have := Finset.card_pos.mpr ⟨n,hn⟩
        omega
      calc
        M (n+1) ≤ q*M n := hgood n hn
        _ ≤ q*(q^G.card*M 0) := mul_le_mul_of_nonneg_left hprev hq
        _ = q^H.card*M 0 := by rw [hcard,pow_succ]; ring
    · have hGeq : G=H := Finset.erase_eq_of_not_mem hn
      calc
        M (n+1) ≤ M n := hstep n (by omega)
        _ ≤ q^H.card*M 0 := by simpa [hGeq] using hprev

end
end R493
