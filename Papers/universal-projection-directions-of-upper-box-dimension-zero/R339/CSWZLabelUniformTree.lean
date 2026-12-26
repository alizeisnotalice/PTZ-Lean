import R339.CSWZUniformTree
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def LabelUniformTree {A V:Type*}[DecidableEq A](F:ℕ→Finset A→V):(n:ℕ)→Finset (TreeWords A n)→Prop
  | 0,P=>P.Nonempty
  | n+1,P=>∃b:ℕ,0<b∧∃z:V,LabelUniformTree F n (parentWords P)∧
      (∀v∈parentWords P,(wordFiber P v).card=b)∧
      (∀v∈parentWords P,F n ((wordFiber P v).image (fun w=>w (Fin.last n)))=z)

lemma labelUniformTree_uniform {A V:Type*}[DecidableEq A](F:ℕ→Finset A→V){n:ℕ}{P:Finset (TreeWords A n)}
    (h:LabelUniformTree F n P):UniformTree n P:=by
  induction n with
  |zero=>exact h
  |succ n ih=>obtain ⟨b,hb,z,hPar,hFib,_⟩:=h;exact ⟨b,hb,ih hPar,hFib⟩

/-- Arbitrary finite-valued geometric labels on actual retained
child sets, uniformized backwards with the exact logarithmic
branching cost and one finite label factor per level.
This is Shmerkin Lemma 2.2 in a literal finite tree model. -/
theorem label_uniform_tree_extract {A V:Type*}[Fintype A][DecidableEq A][Fintype V][DecidableEq V](labelRule:ℕ→Finset A→V)(n:ℕ)(P:Finset (TreeWords A n))(hP:P.Nonempty):
    ∃Q⊆P,LabelUniformTree labelRule n Q∧P.card≤(2*(Nat.log 2 (Fintype.card A)+1)*Fintype.card V)^n*Q.card:=by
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
    have hChoose:∀v:TreeWords A n,∃S:Finset (TreeWords A (n+1)),v∈Ppar→S⊆wordFiber P v∧S.card=2^j:=by
      intro v
      by_cases hv:v∈Ppar
      · obtain ⟨S,hS,hCard⟩:=Finset.exists_subset_card_eq (hBounds v hv).1
        exact ⟨S,fun _=>⟨hS,hCard⟩⟩
      · exact ⟨∅,fun H=>(hv H).elim⟩
    choose S hS using hChoose
    let label:=fun v:TreeWords A n=>labelRule n ((S v).image (fun w=>w (Fin.last n)))
    let C:=fun z:V=>Ppar.filter (fun v=>label v=z)
    have hV:(Finset.univ:Finset V).Nonempty:=by obtain ⟨v,hv⟩:=hPar;exact ⟨label v,Finset.mem_univ _⟩
    obtain ⟨z,hz,hMaxZ⟩:=Finset.exists_max_image Finset.univ (fun z=>(C z).card) hV
    have hCover:Ppar.card≤Fintype.card V*(C z).card:=by
      calc
        _=∑y:V,(C y).card:=Finset.card_eq_sum_card_fiberwise (fun v hv=>Finset.mem_univ _)
        _≤∑_y:V,(C z).card:=Finset.sum_le_sum fun y hy=>hMaxZ y hy
        _=_:=by simp
    have hCN:(C z).Nonempty:=by
      apply Finset.card_pos.mp
      by_contra! H
      rw [Nat.eq_zero_of_le_zero H,mul_zero] at hCover
      exact hPar.card_pos.not_le hCover
    obtain ⟨U,hU,hUunif,hUbound⟩:=ih (C z) hCN
    have hUP:U⊆Ppar:=hU.trans (Finset.filter_subset _ _)
    have hULabel:∀v∈U,label v=z:=fun v hv=>(Finset.mem_filter.mp (hU hv)).2
    let Q:=U.biUnion S
    have hQP:Q⊆P:=fun w hw=>by
      obtain ⟨v,hv,hw⟩:=Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp ((hS v (hUP hv)).1 hw)).1
    have hParents:parentWords Q=U:=by
      ext v
      constructor
      · intro hv
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
        obtain ⟨u,hu,hwS⟩:=Finset.mem_biUnion.mp hw
        have hEq:Fin.init w=u:=(Finset.mem_filter.mp ((hS u (hUP hu)).1 hwS)).2
        rwa [hEq]
      · intro hv
        have hN:(S v).Nonempty:=Finset.card_pos.mp (by rw [(hS v (hUP hv)).2];positivity)
        obtain ⟨w,hw⟩:=hN
        exact Finset.mem_image.mpr ⟨w,Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hS v (hUP hv)).1 hw)).2⟩
    have hFibers:∀v∈U,wordFiber Q v=S v:=by
      intro v hv
      ext w
      constructor
      · intro hw
        obtain ⟨hwQ,hParEq⟩:=Finset.mem_filter.mp hw
        obtain ⟨u,hu,hwS⟩:=Finset.mem_biUnion.mp hwQ
        have hEq:Fin.init w=u:=(Finset.mem_filter.mp ((hS u (hUP hu)).1 hwS)).2
        rwa [←hParEq, hEq]
      · intro hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hS v (hUP hv)).1 hw)).2⟩
    have hUnif:LabelUniformTree labelRule (n+1) Q:=by
      refine ⟨2^j,by positivity,z,?_,?_,?_⟩
      · rwa [hParents]
      · rw [hParents]
        intro v hv
        rw [hFibers v hv,(hS v (hUP hv)).2]
      · rw [hParents]
        intro v hv
        rw [hFibers v hv]
        exact hULabel v hv
    have hQcard:Q.card=U.card*2^j:=by
      rw [wordFiber_card_sum,hParents,Finset.sum_congr rfl (fun v hv=>by rw [hFibers v hv,(hS v (hUP hv)).2])]
      simp
    refine ⟨Q,hQP,hUnif,?_⟩
    calc
      _≤L*(F j).card:=hTotal
      _≤L*(2^(j+1)*Ppar.card):=Nat.mul_le_mul_left _ hFjBound
      _≤L*(2^(j+1)*(Fintype.card V*(C z).card)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hCover)
      _≤L*(2^(j+1)*(Fintype.card V*((2*L*Fintype.card V)^n*U.card))):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUbound))
      _=(2*L*Fintype.card V)^(n+1)*Q.card:=by rw [pow_succ 2,pow_succ (2*L*Fintype.card V),hQcard];ring
end
end R339.CSWZ
