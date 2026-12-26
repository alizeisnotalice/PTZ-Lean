import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
namespace R157
open Set Finset
noncomputable section
set_option maxHeartbeats 800000

/-- A bounded positive-step path beginning below a block of l consecutive
integers, and ending above the block, must visit that block before its
final index. The exact combinatorial argument used in Theorem5.1. -/
theorem bounded_step_hits_block (p:ℕ→ℕ){l N s:ℕ}(hl:0<l)(h0:p 0=0)
    (hStep:∀n<N,1≤p (n+1)-p n∧p (n+1)≤p n+l)
    (hs:l≤s)(hEnd:s<p N):
    ∃i<N,s-l+1≤p i∧p i≤s:=by
  let a:=s-l+1
  have hStart : 0 < a := by unfold a;omega
  have hx : ∃ i : ℕ, a ≤ p i := ⟨N,by unfold a;omega⟩
  let i:=Nat.find hx
  have hi : a ≤ p i := Nat.find_spec hx
  have hiN : i ≤ N := Nat.find_min' hx (by unfold a;omega)
  have hi0 : 0 < i := by
    by_contra! H
    have he:i=0:=by omega
    rw [he,h0] at hi
    omega
  have hPrev : p (i-1) < a := by
    apply lt_of_not_ge
    apply Nat.find_min hx
    change i - 1 < i
    omega
  have hB: p i≤p (i-1)+l:=by
    have h:=(hStep (i-1) (by omega)).2
    convert h using 1 <;> congr 1 <;> omega
  have hHi : p i ≤ s := by unfold a at hPrev;omega
  have hilt : i < N := by
    by_contra! H
    have he : i=N := by omega
    rw [he] at hHi
    omega
  exact ⟨i,hilt,hi,hHi⟩

lemma positive_step_endpoint (p:ℕ→ℕ){N:ℕ}(h0:p 0=0)
    (hStep:∀n<N,1≤p (n+1)-p n):N≤p N:=by
  have H:∀i≤N,i≤p i:=by
    intro i
    induction i with
    |zero=>omega
    |succ i ih=>intro hi;have h:=hStep i (by omega);have H:=ih (by omega);omega
  exact H N le_rfl

theorem bounded_step_uniform_block (p:ℕ→ℕ){l q s:ℕ}(hl:0<l)(h0:p 0=0)
    (hStep:∀n<l+q+1,1≤p (n+1)-p n∧p (n+1)≤p n+l)
    (hs:l≤s)(hq:s<l+q):
    ∃i<l+q+1,s-l+1≤p i∧p i≤s:=
  bounded_step_hits_block p hl h0 hStep hs
    (by have h:=positive_step_endpoint p h0 (fun n hn=>(hStep n hn).1);omega)

end
end R157
