import Directional.BorsukTower
import Directional.Countability
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2300000
abbrev Label (d:ℕ):=Fin d×Bool

def flip (d:ℕ):Label d≃Label d where
  toFun a:=(a.1,!a.2)
  invFun a:=(a.1,!a.2)
  left_inv a:=by cases a; simp
  right_inv a:=by cases a; simp
@[simp] lemma flip_fst (d:ℕ)(a:Label d):(flip d a).1=a.1:=rfl
@[simp] lemma flip_snd (d:ℕ)(a:Label d):(flip d a).2=(!a.2):=rfl
@[simp] lemma flip_twice (d:ℕ)(a:Label d):flip d (flip d a)=a:=by cases a;simp [flip]
lemma flip_ne (d:ℕ)(a:Label d):flip d a≠a:=by
  intro h
  rcases a with ⟨i,b⟩
  cases b <;> simp [flip] at h

lemma admissible_label_card {d:ℕ}{s:Finset (Label d)}(hs:Admissible (flip d) s):
    s.card≤d:=by
  have hI:Set.InjOn Prod.fst (↑s:Set (Label d)):=by
    intro a ha b hb he
    rcases a with ⟨i,a⟩
    rcases b with ⟨j,b⟩
    change i=j at he
    subst j
    by_cases h:a=b
    · subst b;rfl
    · have hb':(flip d (i,a))=(i,b):=by cases a <;> cases b <;> simp_all [flip]
      exact False.elim (hs (i,a) ha (hb'.symm ▸ hb))
  have hCard:=Finset.card_image_of_injOn hI
  have H:=Finset.card_le_univ (s.image Prod.fst)
  simpa [hCard] using H

def initialChain (d:ℕ):ℕ→Chain (Label d)
  | 0 =>if h:0<d then simplex {((⟨0,h⟩:Fin d),true)} else 0
  | n+1 =>if h:n+1<d then
    cone ((⟨n+1,h⟩:Fin d),true) (initialChain d n+relabel (flip d) (initialChain d n))
    else 0

lemma initial_support {d j:ℕ}(hj:j<d):
    Supported (fun s:Finset (Label d)=>s.card=j+1 ∧ Admissible (flip d) s ∧
      ∀ a∈s,a.1.val≤j) (initialChain d j):=by
  induction j with
  |zero=>
    rw [initialChain,dif_pos hj]
    apply supported_simplex
    simp only [Finset.card_singleton,zero_add,true_and]
    refine ⟨?_,?_⟩
    · intro a ha
      have he:a=((⟨0,hj⟩:Fin d),true):=Finset.mem_singleton.mp ha
      rw [he,Finset.mem_singleton]
      exact flip_ne d _
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
  |succ j ih=>
    rw [initialChain,dif_pos hj]
    have hI:=ih (by omega)
    have hBoth:Supported (fun s:Finset (Label d)=>s.card=j+1 ∧ Admissible (flip d) s ∧
        ∀ a∈s,a.1.val≤j) (initialChain d j+relabel (flip d) (initialChain d j)):=by
      refine supported_add hI (supported_relabel hI _ _ ?_)
      intro s hs
      refine ⟨by simpa using hs.1,admissible_relabel _ (flip_twice d) hs.2.1,?_⟩
      intro a ha
      obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
      exact hs.2.2 u hu
    refine supported_cone hBoth _ _ ?_
    intro s hs hnot
    let a:Label d:=((⟨j+1,hj⟩:Fin d),true)
    have hNew:∀ b:Label d,b.1.val=j+1→b∉s:=by
      intro b hb hn
      have H:=hs.2.2 b hn
      omega
    change (insert a s).card=j+1+1 ∧ Admissible (flip d) (insert a s) ∧
      (∀ b∈insert a s,b.1.val≤j+1)
    refine ⟨by rw [Finset.card_insert_of_notMem hnot,hs.1],?_,?_⟩
    · intro b hb hflip
      rcases Finset.mem_insert.mp hb with hb|hb
      · subst b
        rcases Finset.mem_insert.mp hflip with hEq|hmem
        · exact flip_ne d a hEq
        · exact hNew _ rfl hmem
      · rcases Finset.mem_insert.mp hflip with hEq|hmem
        · have H:=congrArg (fun b:Label d=>b.1.val) hEq
          change b.1.val=j+1 at H
          exact hNew b H hb
        · exact hs.2.1 b hb hmem
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact le_rfl
      · exact Nat.le_succ_of_le (hs.2.2 b hb)

lemma initial_boundary_zero {d:ℕ}(hd:0<d):boundary (initialChain d 0)=simplex ∅:=by
  rw [initialChain,dif_pos hd,boundary_simplex]
  simp
lemma initial_boundary_succ {d j:ℕ}(hj:j+1<d):
    boundary (initialChain d (j+1))=initialChain d j+relabel (flip d) (initialChain d j):=by
  induction j with
  |zero=>
    change boundary (initialChain d 1)=_
    rw [show initialChain d 1=cone ((⟨1,hj⟩:Fin d),true) (initialChain d 0+relabel (flip d) (initialChain d 0)) by simp only [initialChain.eq_2,dif_pos hj]]
    have h0:boundary (initialChain d 0+relabel (flip d) (initialChain d 0))=0:=by
      rw [map_add,←relabel_boundary,initial_boundary_zero (by omega),relabel_simplex]
      simp [ZModModule.add_self]
    simpa [h0] using boundary_cone ((⟨1,hj⟩:Fin d),true)
      (initialChain d 0+relabel (flip d) (initialChain d 0))
  |succ j ih=>
    rw [show initialChain d (j+1+1)=cone ((⟨j+1+1,hj⟩:Fin d),true) (initialChain d (j+1)+relabel (flip d) (initialChain d (j+1))) by simp only [initialChain.eq_2,dif_pos hj]]
    have h0:boundary (initialChain d (j+1)+relabel (flip d) (initialChain d (j+1)))=0:=by
      rw [map_add,←relabel_boundary,ih (by omega),map_add,relabel_involution _ (flip_twice d)]
      calc
        _=(initialChain d j+initialChain d j)+(relabel (flip d) (initialChain d j)+relabel (flip d) (initialChain d j)):=by ac_rfl
        _=0:=by rw [ZModModule.add_self,ZModModule.add_self,add_zero]
    simpa [h0] using boundary_cone ((⟨j+1+1,hj⟩:Fin d),true)
      (initialChain d (j+1)+relabel (flip d) (initialChain d (j+1)))
theorem initial_tower {d k:ℕ}(hk:k<d):Tower (flip d) (initialChain d) k:=
  ⟨fun j hj=>supported_mono (initial_support (lt_of_le_of_lt hj hk)) (fun _ H=>⟨H.1,H.2.1⟩),
    initial_boundary_zero (by omega),fun j hj=>initial_boundary_succ (by omega)⟩
end
end Directional.Borsuk
