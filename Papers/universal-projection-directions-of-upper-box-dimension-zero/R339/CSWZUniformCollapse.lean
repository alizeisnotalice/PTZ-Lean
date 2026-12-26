import R339.CSWZUniformTree
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def collapseRelation {A:Type*}[DecidableEq A] (S:Finset ℕ):
    (n:ℕ)→Finset (TreeWords A n)→Finset (TreeWords A n)→Prop
  | 0, P, Q=>Q=P
  | n+1, P, Q=>collapseRelation S n (parentWords P) (parentWords Q)∧
    ∀v∈parentWords Q, (if n∈S then (wordFiber Q v).card=1 else wordFiber Q v=wordFiber P v)

lemma collapse_count_step (S:Finset ℕ)(n:ℕ):
    (S.filter fun i=>i<n+1).card=(S.filter fun i=>i<n).card+(if n∈S then 1 else 0):=by
  by_cases hn:n∈S
  · have hEq:S.filter (fun i=>i<n+1)=insert n (S.filter fun i=>i<n):=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hi,hh⟩
        by_cases he:i=n
        · exact Or.inl he
        · exact Or.inr ⟨hi,by omega⟩
      · rintro (rfl|⟨hi,hh⟩)
        · exact ⟨hn,by omega⟩
        · exact ⟨hi,by omega⟩
    rw [hEq,if_pos hn,Finset.card_insert_of_not_mem]
    simp
  · have hEq:S.filter (fun i=>i<n+1)=S.filter (fun i=>i<n):=by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro h
        refine ⟨h.1,?_⟩
        have hh: i<n+1:=h.2
        exact Nat.lt_of_le_of_ne (by omega) (fun he=>hn (he ▸ h.1))
      · exact fun h=>⟨h.1,by omega⟩
    rw [hEq,if_neg hn,Nat.add_zero]

/-- Actual collapse of prescribed branching levels of a finite
uniform digit tree. Other levels preserve precisely the original
child fiber over every retained parent. The loss is exactly bounded
by alphabet-cardinality to the number of collapsed levels. This
is the singleton form of Shmerkin Lemma 2.5 used in proof 1.5. -/
theorem uniform_tree_collapse {A:Type*}[Fintype A][DecidableEq A](S:Finset ℕ)(n:ℕ)(P:Finset (TreeWords A n))
    (hU:UniformTree n P):
    ∃Q⊆P,UniformTree n Q∧collapseRelation S n P Q∧
      P.card≤(Fintype.card A)^((S.filter fun i=>i<n).card)*Q.card:=by
  induction n with
  |zero=>refine ⟨P,Finset.Subset.refl _,hU,rfl,?_⟩;simp
  |succ n ih=>
    obtain ⟨b,hb,hPar,hFib⟩:=hU
    obtain ⟨U,hUsub,hU,hUR,hLoss⟩:=ih (parentWords P) hPar
    let b':ℕ:=if n∈S then 1 else b
    have hb':0<b':=by unfold b';split <;> omega
    have hChoose:∀v:TreeWords A n,∃F:Finset (TreeWords A (n+1)),v∈U→F⊆wordFiber P v∧F.card=b'∧
        (n∉S→F=wordFiber P v):=by
      intro v
      by_cases hv:v∈U
      · by_cases hn:n∈S
        · obtain ⟨w,hw⟩:=wordFiber_nonempty (hUsub hv)
          exact ⟨{w},fun _=>⟨Finset.singleton_subset_iff.mpr hw,by simp [b',hn],fun h=>(h hn).elim⟩⟩
        · exact ⟨wordFiber P v,fun _=>⟨Finset.Subset.refl _,by rw [hFib v (hUsub hv),show b'=b by simp [b',hn]],fun _=>rfl⟩⟩
      · exact ⟨∅,fun h=>(hv h).elim⟩
    choose F hF using hChoose
    let Q:=U.biUnion F
    have hQP:Q⊆P:=by
      intro x hx
      obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp ((hF v hv).1 hx)).1
    have hParents:parentWords Q=U:=by
      ext v
      constructor
      · intro hv
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
        obtain ⟨u,hu,hwF⟩:=Finset.mem_biUnion.mp hw
        rw [(Finset.mem_filter.mp ((hF u hu).1 hwF)).2]
        exact hu
      · intro hv
        have hN:(F v).Nonempty:=Finset.card_pos.mp (by rw [(hF v hv).2.1];exact hb')
        obtain ⟨w,hw⟩:=hN
        exact Finset.mem_image.mpr ⟨w,Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hF v hv).1 hw)).2⟩
    have hFQ:∀v∈U,wordFiber Q v=F v:=by
      intro v hv
      ext w
      constructor
      · intro hw
        obtain ⟨hwQ,hParEq⟩:=Finset.mem_filter.mp hw
        obtain ⟨u,hu,hwS⟩:=Finset.mem_biUnion.mp hwQ
        have hEq:Fin.init w=u:=(Finset.mem_filter.mp ((hF u hu).1 hwS)).2
        rwa [←hParEq,hEq]
      · intro hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hw⟩,(Finset.mem_filter.mp ((hF v hv).1 hw)).2⟩
    have hQU:UniformTree (n+1) Q:=⟨b',hb',hParents.symm ▸ hU,fun v hv=>by rw [hFQ v (hParents ▸ hv),(hF v (hParents ▸ hv)).2.1]⟩
    have hR:collapseRelation S (n+1) P Q:=by
      refine ⟨hParents.symm ▸ hUR,?_⟩
      intro v hv
      have hvU: v∈U:=hParents ▸ hv
      rw [hFQ v hvU]
      split
      · exact ((hF v hvU).2.1).trans (by unfold b';rw [if_pos (by assumption)])
      · exact (hF v hvU).2.2 (by assumption)
    have hCardP:P.card=(parentWords P).card*b:=by rw [wordFiber_card_sum,Finset.sum_congr rfl fun v hv=>hFib v hv];simp
    have hCardQ:Q.card=U.card*b':=by rw [wordFiber_card_sum,hParents,Finset.sum_congr rfl fun v hv=>by rw [hFQ v hv,(hF v hv).2.1]];simp
    have hbA:b≤Fintype.card A:=by
      obtain ⟨v,hv⟩:=uniformTree_nonempty hPar
      rw [←hFib v hv]
      exact wordFiber_card_le _ _
    refine ⟨Q,hQP,hQU,hR,?_⟩
    rw [hCardP,hCardQ,collapse_count_step]
    by_cases hn:n∈S
    · rw [if_pos hn,pow_succ,show b'=1 by simp [b',hn]]
      exact (Nat.mul_le_mul hLoss hbA).trans_eq (by ring)
    · rw [if_neg hn,Nat.add_zero,show b'=b by simp [b',hn]]
      exact (Nat.mul_le_mul_right b hLoss).trans_eq (by ring)
end
end R339.CSWZ
