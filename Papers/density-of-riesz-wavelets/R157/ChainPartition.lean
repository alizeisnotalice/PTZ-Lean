import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Int.Basic
import Mathlib.Tactic
namespace R157
open Function Set
noncomputable section
set_option maxHeartbeats 1000000
variable {K:Type*}[Zero K]

/-- Root of a unilateral chain: genuinely outside the image of the
integer-frequency injection. -/
abbrev ChainRoot (f:K → K):= {k:K // k∉range f}
abbrev ChainCoordinates (f:K → K):=ℤ ⊕ (ChainRoot f×ℤ×ℕ)

lemma iterate_normal_form_aux (f:K → K)(N:ℕ) {k:K}(hk:k∉range (f^[N])):
    ∃ r:ChainRoot f,∃v:ℕ,(f^[v]) r.1=k:=by
  induction N generalizing k with
  |zero=>exact (hk ⟨k,rfl⟩).elim
  |succ N ih=>
    by_cases H:k∈range f
    · obtain ⟨u,hu⟩:=H
      have hU:u∉range (f^[N]):=by
        rintro ⟨v,hv⟩
        exact hk ⟨v,by rw [Function.iterate_succ_apply',hv,hu]⟩
      obtain ⟨r,v,hv⟩:=ih hU
      exact ⟨r,v+1,by rw [Function.iterate_succ_apply',hv,hu]⟩
    · exact ⟨⟨k,H⟩,0,rfl⟩

lemma iterate_root_unique (f:K → K)(hf:Injective f)(r s:ChainRoot f)(v w:ℕ)
    (h:(f^[v]) r.1=(f^[w]) s.1): r=s ∧ v=w:=by
  have lower:∀ (r s:ChainRoot f) (v w:ℕ),v≤w → (f^[v]) r.1=(f^[w]) s.1 → r=s ∧ v=w:=by
    intro r s v w hvw he
    obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le hvw
    have hR:r.1=(f^[m]) s.1:=by
      apply hf.iterate v
      rw [←Function.iterate_add_apply,←hm]
      exact he
    have hm0:m=0:=by
      by_contra H
      obtain ⟨l,hl⟩:=Nat.exists_eq_succ_of_ne_zero H
      apply r.property
      refine ⟨(f^[l]) s.1,?_⟩
      rw [hR,hl,Function.iterate_succ_apply']
    subst m
    simp only [Function.iterate_zero,id_eq] at hR
    exact ⟨Subtype.ext hR,by omega⟩
  rcases le_total v w with hle|hle
  · exact lower r s v w hle h
  · obtain ⟨he,hn⟩:=lower s r w v hle h.symm
    exact ⟨he.symm,hn.symm⟩

lemma iterate_zero_fix (f:K → K)(hz:f 0=0)(n:ℕ):(f^[n]) 0=0:=by
  induction n with
  |zero=>rfl
  |succ n ih=>rw [Function.iterate_succ_apply',ih,hz]
lemma iterate_root_ne_zero (f:K → K)(hf:Injective f)(hz:f 0=0)(r:ChainRoot f)(n:ℕ):
    (f^[n]) r.1≠0:=by
  intro h
  have hR:r.1=0:=(hf.iterate n) (h.trans (iterate_zero_fix f hz n).symm)
  exact r.property ⟨0,hz.trans hR.symm⟩

/-- Actual coordinates: the first summand is the one bilateral chain
with zero translation, all other chains carry a genuine root and the
initial scale, followed by a nonnegative time. -/
def chainPhysical (f:K → K):ChainCoordinates f → ℤ×K
  | Sum.inl i => (i,0)
  | Sum.inr (r,i,n) => (i+(n:ℤ),(f^[n]) r.1)
def chainAdvance (f:K → K):ChainCoordinates f → ChainCoordinates f
  | Sum.inl i => Sum.inl (i+1)
  | Sum.inr (r,i,n) => Sum.inr (r,i,n+1)

lemma chainPhysical_injective (f:K → K)(hf:Injective f)(hz:f 0=0):Injective (chainPhysical f):=by
  intro a b h
  rcases a with i|⟨r,i,n⟩ <;> rcases b with j|⟨s,j,m⟩
  · exact congrArg Sum.inl (congrArg Prod.fst h)
  · exact (iterate_root_ne_zero f hf hz s m (congrArg Prod.snd h).symm).elim
  · exact (iterate_root_ne_zero f hf hz r n (congrArg Prod.snd h)).elim
  · have he: (f^[n]) r.1=(f^[m]) s.1:=congrArg Prod.snd h
    obtain ⟨hrs,hnm⟩:=iterate_root_unique f hf r s n m he
    subst s;subst m
    have hij:i=j:=add_right_cancel (congrArg Prod.fst h)
    subst j;rfl

lemma chainPhysical_surjective (f:K → K)(hend:∀k:K,k≠0 → ∃N:ℕ,k∉range (f^[N])):
    Surjective (chainPhysical f):=by
  rintro ⟨i,k⟩
  by_cases hk:k=0
  · subst k; exact ⟨Sum.inl i,rfl⟩
  · obtain ⟨N,hN⟩:=hend k hk
    obtain ⟨r,n,hn⟩:=iterate_normal_form_aux f N hN
    refine ⟨Sum.inr (r,i-(n:ℤ),n),?_⟩
    simp only [chainPhysical,hn,sub_add_cancel]

def actualChainEquiv (f:K → K)(hf:Injective f)(hz:f 0=0)
    (hend:∀k:K,k≠0 → ∃N:ℕ,k∉range (f^[N])):ChainCoordinates f≃ℤ×K:=
  Equiv.ofBijective (chainPhysical f) ⟨chainPhysical_injective f hf hz,chainPhysical_surjective f hend⟩

lemma actualChainEquiv_advance (f:K → K)(hz:f 0=0)(x:ChainCoordinates f):
    chainPhysical f (chainAdvance f x)=((chainPhysical f x).1+1,f (chainPhysical f x).2):=by
  rcases x with i|⟨r,i,n⟩
  · simp [chainPhysical,chainAdvance,hz]
  · simp only [chainPhysical,chainAdvance,Function.iterate_succ_apply',Nat.cast_succ,add_assoc]

lemma ChainRoot_nonempty (f:K → K)(hend:∀k:K,k≠0 → ∃N:ℕ,k∉range (f^[N]))[Nontrivial K]:
    Nonempty (ChainRoot f):=by
  by_contra H
  have hS:Surjective f:=by
    intro k
    by_contra hK
    exact H ⟨⟨k,hK⟩⟩
  obtain ⟨k,hk⟩:=exists_ne (0:K)
  obtain ⟨N,hN⟩:=hend k hk
  exact hN ((hS.iterate N) k)

end
end R157
