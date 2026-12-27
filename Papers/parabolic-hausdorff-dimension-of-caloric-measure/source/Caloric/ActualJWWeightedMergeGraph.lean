import Caloric.ActualJWSublevelMerge
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact weighted finite graph receiver for the first-merge proof.
Every edge is paid for once, and a non-root anchor is charged to
one actual incident edge toward the chosen root along a shortest
path. No independence or Euler-characteristic assumption. -/
noncomputable section
open scoped Topology Classical BigOperators
namespace Caloric.Actual
open Set Filter Finset
set_option maxHeartbeats 2600000

def jwWeightedEdgeGraph {ι ε:Type*}(E:Finset ε)(s t:ε→ι):SimpleGraph ι where
  Adj i j:=i≠j∧∃e∈E,(s e=i∧t e=j)∨(s e=j∧t e=i)
  symm:=⟨by
    intro i j h
    obtain ⟨hn,e,he,h⟩:=h
    exact ⟨hn.symm,e,he,h.elim Or.inr Or.inl⟩⟩
  loopless:=⟨by intro i h;exact h.1 rfl⟩

theorem jwWeightedEdgeGraph_connected_of_color {ι ε:Type*}[Nonempty ι]
    (E:Finset ε)(s t:ε→ι)
    (hCut:∀red:ι→Bool,(∃i j,red i≠red j)→∃e∈E,red (s e)≠red (t e)):
    (jwWeightedEdgeGraph E s t).Connected:=by
  let G:=jwWeightedEdgeGraph E s t
  let root:ι:=Classical.choice inferInstance
  have hRoot:∀ j,G.Reachable root j:=by
    intro j
    by_contra hNo
    let red (i:ι):Bool:=decide (G.Reachable root i)
    have hR:red root=true:=by simp [red]
    have hJ:red j=false:=by simp [red,hNo]
    obtain ⟨e,he,hColor⟩:=hCut red ⟨root,j,by simp [hR,hJ]⟩
    have hNe:s e≠t e:=fun h=>hColor (congrArg red h)
    have hAdj:G.Adj (s e) (t e):=⟨hNe,e,he,Or.inl ⟨rfl,rfl⟩⟩
    have hRch:G.Reachable root (s e)↔G.Reachable root (t e):=
      ⟨fun h=>h.trans hAdj.reachable,fun h=>h.trans hAdj.symm.reachable⟩
    exact hColor (by simp [red,hRch])
  exact ⟨fun u v=>(hRoot u).symm.trans (hRoot v)⟩

theorem jwWeightedEdgeGraph_predecessor {ι ε:Type*}(E:Finset ε)(s t:ε→ι)
    (hG:(jwWeightedEdgeGraph E s t).Connected){v root:ι}(hv:v≠root):
    ∃e∈E,∃u,
      ((s e=v∧t e=u)∨(s e=u∧t e=v)) ∧
      (jwWeightedEdgeGraph E s t).dist u root<
        (jwWeightedEdgeGraph E s t).dist v root:=by
  let G:=jwWeightedEdgeGraph E s t
  obtain ⟨p,hp⟩:=hG.exists_walk_length_eq_dist v root
  obtain ⟨u,h,p',rfl⟩:=p.exists_eq_cons_of_ne hv
  change p'.length+1=G.dist v root at hp
  have hTail:=G.dist_le p'
  obtain ⟨_,e,he,hEnds⟩:=h
  refine ⟨e,he,u,hEnds,?_⟩
  change G.dist u root<G.dist v root
  omega

/-- Every vertex except root pays its nonnegative birth height to
a distinct actual edge. Endpoint orientation is chosen by shortest
path distance, so the same edge cannot be used twice. -/
theorem jw_weighted_connected_edges {ι ε:Type*}[Fintype ι]
    (E:Finset ε)(s t:ε→ι)(c:ι→ℝ)(w:ε→ℝ)(root:ι)
    (hG:(jwWeightedEdgeGraph E s t).Connected)
    (hW:∀e∈E,0≤w e∧c (s e)≤w e∧c (t e)≤w e):
    (∑i,c i)-c root≤∑e∈E,w e:=by
  classical
  let G:=jwWeightedEdgeGraph E s t
  let A:Finset ι:=Finset.univ.erase root
  have hPred(v:ι)(hv:v∈A):
      ∃e∈E,∃u,((s e=v∧t e=u)∨(s e=u∧t e=v))∧G.dist u root<G.dist v root:=
    jwWeightedEdgeGraph_predecessor E s t hG (Finset.mem_erase.mp hv).1
  -- Outside A no predecessor is needed. Replace the default using
  -- an arbitrary edge if A nonempty; the empty case is separate.
  by_cases hA:A.Nonempty
  · obtain ⟨v₀,hv₀⟩:=hA
    obtain ⟨e₀,he₀,_⟩:=hPred v₀ hv₀
    let f (v:ι):ε:=if hv:v∈A then Classical.choose (hPred v hv) else e₀
    have hf(v:ι)(hv:v∈A):f v∈E∧∃u,
        ((s (f v)=v∧t (f v)=u)∨(s (f v)=u∧t (f v)=v))∧G.dist u root<G.dist v root:=by
      simp only [f,dif_pos hv]
      exact Classical.choose_spec (hPred v hv)
    have hInj: Set.InjOn f A:=by
      intro i hi j hj hij
      obtain ⟨_,u,hU,hDistU⟩:=hf i hi
      obtain ⟨_,v,hV,hDistV⟩:=hf j hj
      rw [←hij] at hV
      rcases hU with ⟨hsi,htu⟩|⟨hsu,hti⟩ <;> rcases hV with ⟨hsj,htv⟩|⟨hsv,htj⟩
      · exact hsi.symm.trans hsj
      · have hIU:i=v:=hsi.symm.trans hsv
        have hJU:j=u:=htj.symm.trans htu
        rw [←hIU] at hDistV
        rw [←hJU] at hDistU
        omega
      · have hIU:i=v:=hti.symm.trans htv
        have hJU:j=u:=hsj.symm.trans hsu
        rw [←hIU] at hDistV
        rw [←hJU] at hDistU
        omega
      · exact hti.symm.trans htj
    have hBound(v:ι)(hv:v∈A):c v≤w (f v):=by
      obtain ⟨he,u,hEnds,_⟩:=hf v hv
      rcases hEnds with ⟨h,_⟩|⟨_,h⟩
      · simpa only [h] using (hW _ he).2.1
      · simpa only [h] using (hW _ he).2.2
    have hSum:∑v∈A,c v≤∑e∈E,w e:=calc
      _≤∑v∈A,w (f v):=Finset.sum_le_sum hBound
      _=∑e∈A.image f,w e:=(Finset.sum_image hInj).symm
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg
        (fun e he=>by obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp he;exact (hf v hv).1)
        (fun e he _=>(hW e he).1)
    have hEq:∑v∈A,c v=(∑v,c v)-c root:=by
      have H:=Finset.sum_erase_add (s:=Finset.univ) c (Finset.mem_univ root)
      change (∑v∈A,c v)+c root=∑v,c v at H
      linarith
    exact hEq ▸ hSum
  · have hEmpty:A=∅:=Finset.not_nonempty_iff_eq_empty.mp hA
    have hEq:=Finset.sum_erase_add (s:=Finset.univ) c (Finset.mem_univ root)
    change (∑v∈A,c v)+c root=∑v,c v at hEq
    rw [hEmpty,Finset.sum_empty,zero_add] at hEq
    rw [←hEq,sub_self]
    exact Finset.sum_nonneg fun e he=>(hW e he).1

#print axioms jwWeightedEdgeGraph_connected_of_color
#print axioms jw_weighted_connected_edges
end Caloric.Actual
