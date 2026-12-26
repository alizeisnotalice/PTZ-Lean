import R339.CSWZMaxBranchSum
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

lemma branchData_parent {d L n:ℕ}{P:Finset (Param d)}{R:ℕ→ℕ}
    (hPg:GridPoints (baseScale L (n+1)) P)(h:branchData L (n+1) P R):
    branchData L n (cubeParent L n P) R:=by
  refine ⟨(cubeUniform_levels hPg h.1).1 n (Nat.le_succ n),?_⟩
  intro i hi
  obtain ⟨H1,H2,H⟩:=h.2 i (by omega)
  refine ⟨H1,H2,?_⟩
  rw [cubeParent_nested hi.le,cubeParent_nested (by omega:i+1≤n)]
  exact H

/-- General, exact downward branch pruning: at each level a
prescribed number of actual children can be retained inside any
monotone admissible class. The backwards construction retains
all admissible selected children at every kept parent. -/
theorem uniform_branch_prune {d L n:ℕ}{P:Finset (Param d)}{R R':ℕ→ℕ}
    (hPg:GridPoints (baseScale L n) P)(h:branchData L n P R)
    (Good:ℕ→Param d→Finset (Param d)→Prop)
    (hMono:∀i u A B,A⊆B→Good i u B→Good i u A)
    (hR:∀i<n,0<R' i∧R' i≤R i)
    (hChoose:∀i<n,∀u∈cubeParent L i P,
      ∃F⊆cubeChildren L i (cubeParent L (i+1) P) u,R' i≤F.card∧Good i u F):
    ∃Q⊆P,branchData L n Q R'∧
      ∀i<n,∀u∈cubeParent L i Q,Good i u (cubeChildren L i (cubeParent L (i+1) Q) u):=by
  induction n generalizing P with
  |zero=>exact ⟨P,Finset.Subset.refl _,⟨h.1,by simp⟩,by simp⟩
  |succ n ih=>
    let Ppar:=cubeParent L n P
    have hPgPar:=cubeParent_grid L n P
    have hDataPar:=branchData_parent hPg h
    have hChoosePar:∀i<n,∀u∈cubeParent L i Ppar,
      ∃F⊆cubeChildren L i (cubeParent L (i+1) Ppar) u,R' i≤F.card∧Good i u F:=by
      intro i hi u hu
      rw [cubeParent_nested hi.le] at hu
      rw [cubeParent_nested (by omega:i+1≤n)]
      exact hChoose i (by omega) u hu
    obtain ⟨U,hU,hUData,hUGood⟩:=ih hPgPar hDataPar (fun i hi=>hR i (by omega)) hChoosePar
    have hSelect:∀u:Param d,∃F:Finset (Param d),u∈U→
      F⊆cubeChildren L n P u∧F.card=R' n∧Good n u F:=by
      intro u
      by_cases hu:u∈U
      · obtain ⟨F,hF,hFC,hG⟩:=hChoose n (Nat.lt_succ_self n) u (hU hu)
        rw [cubeParent_id hPg] at hF
        obtain ⟨F',hF',hFcard⟩:=Finset.exists_subset_card_eq hFC
        exact ⟨F',fun _=>⟨hF'.trans hF,hFcard,hMono n u F' F hF' hG⟩⟩
      · exact ⟨∅,fun H=>(hu H).elim⟩
    choose F hF using hSelect
    let Q:=U.biUnion F
    have hQ:Q⊆P:=by
      intro x hx
      obtain ⟨u,hu,hx⟩:=Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp ((hF u hu).1 hx)).1
    have hQg:=gridPoint_subset hPg hQ
    have hParent:cubeParent L n Q=U:=by
      ext u
      constructor
      · intro hu
        obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
        obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
        rw [(Finset.mem_filter.mp ((hF v hv).1 hx)).2]
        exact hv
      · intro hu
        have hN:(F u).Nonempty:=Finset.card_pos.mp (by rw [(hF u hu).2.1];exact (hR n (Nat.lt_succ_self n)).1)
        obtain ⟨x,hx⟩:=hN
        exact Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨u,hu,hx⟩,(Finset.mem_filter.mp ((hF u hu).1 hx)).2⟩
    have hChild:∀u∈U,cubeChildren L n Q u=F u:=by
      intro u hu
      ext x
      constructor
      · intro hx
        obtain ⟨hxQ,hxu⟩:=Finset.mem_filter.mp hx
        obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hxQ
        have he:snap (baseScale L n) x=v:=(Finset.mem_filter.mp ((hF v hv).1 hx)).2
        rwa [←hxu,he]
      · intro hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨u,hu,hx⟩,(Finset.mem_filter.mp ((hF u hu).1 hx)).2⟩
    have hQU:CubeUniform L (n+1) Q:=⟨R' n,(hR n (Nat.lt_succ_self n)).1,hParent.symm ▸ hUData.1,
      fun u hu=>by rw [hChild u (hParent ▸ hu),(hF u (hParent ▸ hu)).2.1]⟩
    have hQD:branchData L (n+1) Q R':=by
      refine ⟨hQU,?_⟩
      intro i hi
      by_cases he:i=n
      · subst i
        refine ⟨(hR n (Nat.lt_succ_self n)).1,(hR n (Nat.lt_succ_self n)).2.trans (h.2 n (Nat.lt_succ_self n)).2.1,?_⟩
        intro u hu
        rw [cubeParent_id hQg,hChild u (hParent ▸ hu),(hF u (hParent ▸ hu)).2.1]
      · have hi':i<n:=by omega
        obtain ⟨H1,H2,H⟩:=hUData.2 i hi'
        refine ⟨H1,H2,?_⟩
        rw [←hParent,cubeParent_nested hi'.le,cubeParent_nested (by omega:i+1≤n)] at H
        exact H
    refine ⟨Q,hQ,hQD,?_⟩
    intro i hi u hu
    by_cases he:i=n
    · subst i
      rw [cubeParent_id hQg,hChild u (hParent ▸ hu)]
      exact (hF u (hParent ▸ hu)).2.2
    · have hi':i<n:=by omega
      rw [←cubeParent_nested hi'.le,hParent] at hu
      have H:=hUGood i hi' u hu
      rwa [←hParent,cubeParent_nested (by omega:i+1≤n)] at H

end
end R339.CSWZ
