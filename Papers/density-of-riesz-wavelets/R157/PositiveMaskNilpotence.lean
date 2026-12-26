import R157.BlockCrossing
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
namespace R157
open Set Function Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {α E:Type*}[AddCommMonoid E]

/-- Finite positive-frequency mask receiver on actual integer scale
and an arbitrary measurable dynamical coordinate. No operator
nilpotence is imposed in the definition. -/
def positiveMaskAct (τ:α→α)(l:ℕ)(b:ℕ→α→AddMonoid.End E)(f:ℤ×α→E)(z:ℤ×α):E:=
  ∑j∈Finset.Icc 1 l,b j z.2 (f (z.1-(j:ℤ),(τ^[j]) z.2))

lemma positiveMaskAct_add (τ:α→α)(l:ℕ)(b:ℕ→α→AddMonoid.End E)(f g:ℤ×α→E):
    positiveMaskAct τ l b (f+g)=positiveMaskAct τ l b f+positiveMaskAct τ l b g:=by
  funext z
  simp [positiveMaskAct,map_add,Finset.sum_add_distrib]

lemma positiveMaskAct_nonzero_step (τ:α→α)(l:ℕ)(b:ℕ→α→AddMonoid.End E)
    (f:ℤ×α→E)(z:ℤ×α)(h:positiveMaskAct τ l b f z≠0):
    ∃j:ℕ,1≤j∧j≤l∧b j z.2≠0∧f (z.1-(j:ℤ),(τ^[j]) z.2)≠0:=by
  classical
  have H:∃j∈Finset.Icc 1 l,b j z.2 (f (z.1-(j:ℤ),(τ^[j]) z.2))≠0:=by
    by_contra! H
    exact h (Finset.sum_eq_zero H)
  obtain ⟨j,hj,hjN⟩:=H
  refine ⟨j,(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2,?_ ,?_⟩
  · intro he
    exact hjN (by rw [he];rfl)
  · intro he
    exact hjN (by rw [he,map_zero])

/-- A nonzero N-fold iterate furnishes a length-N path avoiding all
erased starting times. The proof uses an actual nonzero summand at
each stage and so does not assume commutativity of matrix masks. -/
theorem positiveMask_surviving_path (τ:α→α)(l:ℕ)(b:ℕ→α→AddMonoid.End E)
    (S:Set α)(hErase:∀j,1≤j→j≤l→∀x∈S,b j x=0):
    ∀(N:ℕ)(f:ℤ×α→E)(z:ℤ×α),
      ((positiveMaskAct τ l b)^[N]) f z≠0→
      ∃p:ℕ→ℕ,p 0=0∧
        (∀n<N,1≤p (n+1)-p n∧p (n+1)≤p n+l)∧
        (∀n<N,(τ^[p n]) z.2∉S):=by
  intro N
  induction N with
  |zero =>
    intro f z h
    exact ⟨fun _=>0,rfl,fun n hn=>False.elim (Nat.not_lt_zero _ hn),
      fun n hn=>False.elim (Nat.not_lt_zero _ hn)⟩
  |succ N ih=>
    intro f z h
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨j,hj1,hjl,hb,hInner⟩:=positiveMaskAct_nonzero_step τ l b
      (((positiveMaskAct τ l b)^[N]) f) z h
    let z':ℤ×α:=(z.1-(j:ℤ),(τ^[j]) z.2)
    obtain ⟨p,hp0,hStep,hAvoid⟩:=ih f z' hInner
    let p':ℕ→ℕ:=fun n=>match n with
      |0=>0
      |n+1=>j+p n
    refine ⟨p',rfl,?_ ,?_⟩
    · intro n hn
      cases n with
      |zero=>simpa [p',hp0] using And.intro hj1 hjl
      |succ n=>
        obtain ⟨h1,h2⟩:=hStep n (by omega)
        simp only [p']
        omega
    · intro n hn
      cases n with
      |zero=>
        simp only [p',Function.iterate_zero,Function.id_def]
        exact fun he=>hb (hErase j hj1 hjl z.2 he)
      |succ n=>
        have H:=hAvoid n (by omega)
        change (τ^[j+p n]) z.2∉S
        rw [add_comm j (p n),Function.iterate_add_apply]
        exact H

/-- The actual finite-path positive mask operator is nilpotent when
the orbit block construction supplies one erased block of length l
within the common horizon. The theorem holds for all matrix sizes
and arbitrary additive target group. -/
theorem actual_positiveMask_nilpotence (τ:α→α)(l q:ℕ)(hl:0<l)
    (b:ℕ→α→AddMonoid.End E)(S:Set α)
    (hErase:∀j,1≤j→j≤l→∀x∈S,b j x=0)
    (hBlock:∀x,∃s:ℕ,l≤s∧s<l+q∧∀ i : ℕ, s - l + 1 ≤ i → i ≤ s → (τ^[i]) x∈S):
    ∀f:ℤ×α→E,((positiveMaskAct τ l b)^[l+q+1]) f=0:=by
  intro f
  funext z
  by_contra! H
  obtain ⟨p,h0,hStep,hAvoid⟩:=positiveMask_surviving_path τ l b S hErase (l+q+1) f z H
  obtain ⟨s,hs,hq,hS⟩:=hBlock z.2
  obtain ⟨i,hi,hi1,hi2⟩:=bounded_step_uniform_block p hl h0 hStep hs hq
  exact hAvoid i hi (hS _ hi1 hi2)
end
end R157
