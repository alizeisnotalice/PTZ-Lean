import Directional.ActualComplexity
namespace Directional
open Set
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {V:Type*}[AddCommGroup V][Module ℝ V]

/-- Every literal depth witness has finite leaves carrying exactly the
same denominator and all path tests. -/
theorem actual_tree_finite_witness (h:Form V)(η:ℝ)(n:ℕ)(S:Set V)(ht:HasTree h η n S):
    ∃ T:Finset V,(↑T:Set V)⊆S∧HasTree h η n (↑T:Set V):=by
  classical
  induction n generalizing S with
  |zero=>
    obtain ⟨u,hu,hun⟩:=ht
    exact ⟨{u},by simpa using hu,⟨u,by simp,hun⟩⟩
  |succ n ih=>
    obtain ⟨l,h0,h1⟩:=ht
    obtain ⟨T0,hs0,ht0⟩:=ih _ h0
    obtain ⟨T1,hs1,ht1⟩:=ih _ h1
    refine ⟨T0∪T1,?_ ,⟨l,?_,?_⟩⟩
    · intro u hu
      rcases Finset.mem_union.mp hu with hu|hu
      · exact (hs0 hu).1
      · exact (hs1 hu).1
    · apply ht0.mono
      intro u hu
      exact ⟨Finset.mem_union_left _ hu,(hs0 hu).2⟩
    · apply ht1.mono
      intro u hu
      exact ⟨Finset.mem_union_right _ hu,(hs1 hu).2⟩
 
theorem actual_weight_finite_witness (h:Form V)(η:ℝ)(S:Set V)(k:ℕ)
    (hk:treeWeight h η S=(k:ℕ∞)):
    ∃ T:Finset V,(↑T:Set V)⊆S∧treeWeight h η (↑T:Set V)=treeWeight h η S:=by
  classical
  cases k with
  |zero=>
    refine ⟨∅,by simp,?_⟩
    rw [hk]
    exact le_antisymm ((treeWeight_mono (show (↑(∅:Finset V):Set V)⊆S by simp)).trans hk.le) (zero_le _)
  |succ k=>
    have ht:HasTree h η k S:=by
      by_contra hn
      have H:=treeWeight_le_iff.mpr hn
      rw [hk,ENat.coe_le_coe] at H
      omega
    obtain ⟨T,hT,hTree⟩:=actual_tree_finite_witness h η k S ht
    exact ⟨T,hT,le_antisymm (treeWeight_mono hT) (hk ▸ depth_le_weight hTree)⟩

variable [FiniteDimensional ℝ V]

/-- A finite subset simultaneously retains the whole span and every
member of any prescribed finite list of finite actual ranks. -/
theorem actual_simultaneous_finite_witness {k:ℕ}(h:Fin k→Form V)(η:ℝ)(S:Set V)
    (hr:∀ i,treeWeight (h i) η S≠⊤):
    ∃ T:Finset V,(↑T:Set V)⊆S ∧ Submodule.span ℝ (↑T:Set V)=Submodule.span ℝ S ∧
      ∀ i,treeWeight (h i) η (↑T:Set V)=treeWeight (h i) η S:=by
  classical
  obtain ⟨B,hB,_,hspan,_⟩:=Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  have hE:∀ i,∃ T:Finset V,(↑T:Set V)⊆S ∧ treeWeight (h i) η (↑T:Set V)=treeWeight (h i) η S:=by
    intro i
    obtain ⟨r,hr⟩:=ENat.ne_top_iff_exists.mp (hr i)
    exact actual_weight_finite_witness (h i) η S r hr.symm
  choose T hT hTr using hE
  let U:=B∪Finset.univ.biUnion T
  have hU:(↑U:Set V)⊆S:=by
    intro u hu
    rcases Finset.mem_union.mp hu with h|h
    · exact hB h
    · obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp h
      exact hT i hi
  refine ⟨U,hU,le_antisymm (Submodule.span_mono hU) (hspan ▸ Submodule.span_mono ?_),?_⟩
  · intro u hu
    exact Finset.mem_union_left _ hu
  · intro i
    refine le_antisymm (treeWeight_mono hU) ?_
    rw [←hTr i]
    exact treeWeight_mono (fun u hu=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩))

/-- Joining two finite full-rank witnesses under one new test is
impossible. This is the precise separation hypothesis used by selection,
not merely an absence of numerically observed separation. -/
theorem actual_rank_witness_no_separation {k:ℕ}(h:Fin k→Form V)(η:ℝ)(S:Set V)
    (hr:∀ i,treeWeight (h i) η S≠⊤)
    (hn:∀ i u,u∈S→h i u≠0)(hSn:S.Nonempty)
    (i:Fin k){T0 T1:Finset V}
    (h0:(↑T0:Set V)⊆S)(h1:(↑T1:Set V)⊆S)
    (he0:treeWeight (h i) η (↑T0:Set V)=treeWeight (h i) η S)
    (he1:treeWeight (h i) η (↑T1:Set V)=treeWeight (h i) η S)
    (l:Form V)
    (hL0:∀ u∈T0,|l u/h i u-0| ≤ η)
    (hL1:∀ u∈T1,|l u/h i u-1| ≤ η):False:=by
  classical
  obtain ⟨r,hr⟩:=ENat.ne_top_iff_exists.mp (hr i)
  have hN:HasTree (h i) η 0 S:=by
    obtain ⟨u,hu⟩:=hSn
    exact ⟨u,hu,hn i u hu⟩
  have hpos:(1:ℕ∞)≤(r:ℕ∞):=hr ▸ depth_le_weight hN
  have hrpos:1≤r:=by exact_mod_cast hpos
  let n:=r-1
  have hnr:n+1=r:=by dsimp [n];omega
  have hT0:HasTree (h i) η n (↑T0:Set V):=by
    by_contra H
    have H0:=treeWeight_le_iff.mpr H
    rw [he0,←hr,ENat.coe_le_coe] at H0
    omega
  have hT1:HasTree (h i) η n (↑T1:Set V):=by
    by_contra H
    have H0:=treeWeight_le_iff.mpr H
    rw [he1,←hr,ENat.coe_le_coe] at H0
    omega
  have hB0:(↑T0:Set V)⊆band (h i) l η 0 S:=fun u hu=>⟨h0 hu,hn i u (h0 hu),hL0 u hu⟩
  have hB1:(↑T1:Set V)⊆band (h i) l η 1 S:=fun u hu=>⟨h1 hu,hn i u (h1 hu),hL1 u hu⟩
  have H:HasTree (h i) η (n+1) S:=⟨l,hT0.mono hB0,hT1.mono hB1⟩
  rw [hnr] at H
  exact (treeWeight_le_iff.mp hr.symm.le) H

end
end Directional
