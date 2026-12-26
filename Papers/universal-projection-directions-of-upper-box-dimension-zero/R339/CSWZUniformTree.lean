import Mathlib
namespace R339.CSWZ
open Finset Set
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

abbrev TreeWords (A:Type*) (n:ℕ):=Fin n→A
def parentWords {A:Type*}[DecidableEq A]{n:ℕ}(P:Finset (TreeWords A (n+1))):Finset (TreeWords A n):=P.image Fin.init
def wordFiber {A:Type*}[DecidableEq A]{n:ℕ}(P:Finset (TreeWords A (n+1)))(v:TreeWords A n):Finset (TreeWords A (n+1)):=P.filter fun w=>Fin.init w=v
lemma wordFiber_nonempty {A:Type*}[DecidableEq A]{n:ℕ}{P:Finset (TreeWords A (n+1))}{v:TreeWords A n}(hv:v∈parentWords P):
    (wordFiber P v).Nonempty:=by
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
  exact ⟨w,Finset.mem_filter.mpr ⟨hw,rfl⟩⟩
lemma wordFiber_card_le {A:Type*}[Fintype A][DecidableEq A]{n:ℕ}(P:Finset (TreeWords A (n+1)))(v:TreeWords A n):
    (wordFiber P v).card≤Fintype.card A:=by
  have hInj:Set.InjOn (fun w:TreeWords A (n+1)=>w (Fin.last n)) (wordFiber P v:Set (TreeWords A (n+1))):=by
    intro w hw z hz h
    have hwI:Fin.init w=v:=(Finset.mem_filter.mp hw).2
    have hzI:Fin.init z=v:=(Finset.mem_filter.mp hz).2
    change w (Fin.last n)=z (Fin.last n) at h
    rw [←Fin.snoc_init_self w,←Fin.snoc_init_self z,hwI,hzI,h]
  rw [←Finset.card_image_of_injOn hInj]
  exact Finset.card_le_univ _
lemma wordFiber_card_sum {A:Type*}[DecidableEq A]{n:ℕ}(P:Finset (TreeWords A (n+1))):
    P.card=∑v∈parentWords P,(wordFiber P v).card:=
  Finset.card_eq_sum_card_fiberwise fun w hw=>Finset.mem_image_of_mem _ hw

/-- Uniform finite rooted tree, defined recursively at the finest
level: the parent tree is uniform and every retained parent has the
same positive number of actual children. -/
def UniformTree {A:Type*}[DecidableEq A]:(n:ℕ)→Finset (TreeWords A n)→Prop
  | 0,P => P.Nonempty
  | n+1,P => ∃b:ℕ,0<b∧UniformTree n (parentWords P)∧∀v∈parentWords P,(wordFiber P v).card=b
lemma uniformTree_nonempty {A:Type*}[DecidableEq A]{n:ℕ}{P:Finset (TreeWords A n)}(h:UniformTree n P):P.Nonempty:=by
  induction n with
  |zero=>exact h
  |succ n ih=>
    obtain ⟨b,hb,hPar,hFib⟩:=h
    obtain ⟨v,hv⟩:=ih hPar
    obtain ⟨w,hw,_⟩:=Finset.mem_image.mp hv
    exact ⟨w,hw⟩

/-- Pure finite uniformisation, losing at most 2(1+log₂ |alphabet|)
per level instead of a power of the full branching cardinal. This
is the actual combinatorial core of CSWZ II Lemma 2.16. -/
theorem uniform_tree_extract {A:Type*}[Fintype A][DecidableEq A](n:ℕ)(P:Finset (TreeWords A n))(hP:P.Nonempty):
    ∃Q⊆P,UniformTree n Q∧P.card≤(2*(Nat.log 2 (Fintype.card A)+1))^n*Q.card:=by
  induction n with
  |zero=>exact ⟨P,Finset.Subset.refl _,hP,by simp⟩
  |succ n ih=>
    let L:=Nat.log 2 (Fintype.card A)+1
    let bin:=fun w:TreeWords A (n+1)=>Nat.log 2 ((wordFiber P (Fin.init w)).card)
    let F:=fun j:ℕ=>P.filter fun w=>bin w=j
    have hBin:∀w∈P,bin w∈Finset.range L:=by
      intro w hw
      have hFib:0<(wordFiber P (Fin.init w)).card:=(wordFiber_nonempty (Finset.mem_image_of_mem _ hw)).card_pos
      have H:=wordFiber_card_le P (Fin.init w)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_log_le_self 2 hFib.ne').trans H)))
    have hL: (Finset.range L).Nonempty:=⟨0,Finset.mem_range.mpr (by dsimp [L];omega)⟩
    obtain ⟨j,hj,hMax⟩:=Finset.exists_max_image (Finset.range L) (fun j=>(F j).card) hL
    have hTotal:P.card≤L*(F j).card:=by
      calc
        _=∑l∈Finset.range L,(F l).card:=Finset.card_eq_sum_card_fiberwise hBin
        _≤∑l∈Finset.range L,(F j).card:=Finset.sum_le_sum fun l hl=>hMax l hl
        _=_:=by simp
    have hFj:(F j).Nonempty:=by
      apply Finset.card_pos.mp
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0,mul_zero] at hTotal
      exact hP.card_pos.not_le hTotal
    let Ppar:=parentWords (F j)
    have hPar:Ppar.Nonempty:=hFj.image _
    have hBounds:∀v∈Ppar,2^j≤(wordFiber P v).card∧(wordFiber P v).card<2^(j+1):=by
      intro v hv
      obtain ⟨w,hw,hv⟩:=Finset.mem_image.mp hv
      have hwP: w∈P:=(Finset.mem_filter.mp hw).1
      have hLog:Nat.log 2 ((wordFiber P (Fin.init w)).card)=j:=(Finset.mem_filter.mp hw).2
      have hFib:0<(wordFiber P (Fin.init w)).card:=(wordFiber_nonempty (Finset.mem_image_of_mem _ hwP)).card_pos
      rw [←hv,←hLog]
      exact ⟨Nat.pow_log_le_self 2 hFib.ne',Nat.lt_pow_succ_log_self (by norm_num) _⟩
    have hFjBound:(F j).card≤(2^(j+1))*Ppar.card:=by
      rw [wordFiber_card_sum]
      calc
        _≤∑v∈Ppar,2^(j+1):=Finset.sum_le_sum fun v hv=> (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hBounds v hv).2.le
        _=_:=by simp [Nat.mul_comm]
    obtain ⟨U,hU,hUunif,hUbound⟩:=ih Ppar hPar
    have hUN:=uniformTree_nonempty hUunif
    have hChoose:∀v:TreeWords A n,∃S:Finset (TreeWords A (n+1)),v∈U→S⊆wordFiber P v∧S.card=2^j:=by
      intro v
      by_cases hv:v∈U
      · obtain ⟨S,hS,hCard⟩:=Finset.exists_subset_card_eq (hBounds v (hU hv)).1
        exact ⟨S,fun _=>⟨hS,hCard⟩⟩
      · exact ⟨∅,fun H=>(hv H).elim⟩
    choose S hS using hChoose
    let Q:=U.biUnion S
    have hQP:Q⊆P:=fun w hw=>by
      obtain ⟨v,hv,hw⟩:=Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp ((hS v hv).1 hw)).1
    have hParents:parentWords Q=U:=by
      ext v
      constructor
      · intro hv
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
        obtain ⟨u,hu,hwS⟩:=Finset.mem_biUnion.mp hw
        have hEq:Fin.init w=u:=(Finset.mem_filter.mp ((hS u hu).1 hwS)).2
        rwa [hEq]
      · intro hv
        have hN:(S v).Nonempty:=Finset.card_pos.mp (by rw [(hS v hv).2];positivity)
        obtain ⟨w,hw⟩:=hN
        exact Finset.mem_image.mpr ⟨w,Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hS v hv).1 hw)).2⟩
    have hFibers:∀v∈U,wordFiber Q v=S v:=by
      intro v hv
      ext w
      constructor
      · intro hw
        obtain ⟨hwQ,hParEq⟩:=Finset.mem_filter.mp hw
        obtain ⟨u,hu,hwS⟩:=Finset.mem_biUnion.mp hwQ
        have hEq:Fin.init w=u:=(Finset.mem_filter.mp ((hS u hu).1 hwS)).2
        rwa [←hParEq, hEq]
      · intro hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hS v hv).1 hw)).2⟩
    have hUnif:UniformTree (n+1) Q:=by
      refine ⟨2^j,by positivity,?_,?_⟩
      · rwa [hParents]
      · rw [hParents]
        intro v hv
        rw [hFibers v hv,(hS v hv).2]
    have hQcard:Q.card=U.card*2^j:=by
      rw [wordFiber_card_sum,hParents,Finset.sum_congr rfl (fun v hv=>by rw [hFibers v hv,(hS v hv).2])]
      simp
    refine ⟨Q,hQP,hUnif,?_⟩
    calc
      _≤L*(F j).card:=hTotal
      _≤L*(2^(j+1)*Ppar.card):=Nat.mul_le_mul_left _ hFjBound
      _≤L*(2^(j+1)*((2*L)^n*U.card)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUbound)
      _=(2*L)^(n+1)*Q.card:=by rw [pow_succ 2,pow_succ (2*L),hQcard];ring
end
end R339.CSWZ
