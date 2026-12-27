import Caloric.ActualJWSublevelMergeNoMix
import Caloric.ActualJWWeightedMergeGraph

/-! Critical weighted merge inequality with actual finite anchor
components and local sector certificates. The global connected
edge graph is constructed and proved connected using the actual
compact first-mixing cut theorem, not assumed. Critical slots
remain bounded by the actual incident component cardinal. -/
noncomputable section
open scoped Topology Classical BigOperators
namespace Caloric.Actual
open Set Filter Metric Finset
set_option maxHeartbeats 5000000

def jwLowerSectorCertificate (G:ℂ→ℝ)(p:ℂ)(b:ℕ):Prop:=
  ∃N:Set ℂ,N∈𝓝 p ∧ ∃T:Finset ℂ,∃S:ℂ→Set ℂ,
    T.card≤b∧(∀q∈T,IsPreconnected (S q))∧
    N∩jwStrictSublevel G (G p)=⋃q∈T,S q

theorem jw_lower_sector_incidence {G:ℂ→ℝ}{p:ℂ}{b:ℕ}
    (h: jwLowerSectorCertificate G p b)
    (F:Finset (Set ℂ))
    (hF:∀C∈F,∃x∈jwStrictSublevel G (G p),C=connectedComponentIn (jwStrictSublevel G (G p)) x):
    (F.filter (fun C=>p∈closure C)).card≤b:=by
  obtain ⟨N,hN,T,S,hCard,hSC,hCover⟩:=h
  exact (jw_local_component_incidence hN T S hSC hCover F hF).trans hCard

/-- Actual finite critical weighted budget with explicit local
geometric certificates. All star edges arise from distinct real
sublevel component closures; connectedness follows via the first
mixed level for each nontrivial coloring. -/
theorem jw_weighted_critical_merge {ι κ:Type*}[Fintype ι][Fintype κ]
    (G:ℂ→ℝ)(hG:Continuous G)(hProper:∀t:ℝ,IsCompact {z|G z≤t})
    (a:ι→ℂ)(P:ι→Set ℂ)(p:κ→ℂ)(m:κ→ℕ)(root:ι)
    (hPos:∀i,0≤G (a i))(hA:∀i,a i∈P i)(hPclosed:∀i,IsClosed (P i))
    (hFlat:∀i,∀z∈P i,G z=G (a i))(hDisj:Pairwise (fun i j=>Disjoint (P i) (P j)))
    (hBirth:∀i,Disjoint (P i) (closure (jwStrictSublevel G (G (a i)))))
    (hMin:∀y:ℂ,IsLocalMin G y→∃i:ι,∃Q:Set ℂ,
      IsPreconnected Q∧y∈Q∧a i∈Q∧∀z∈Q,G z=G y)
    (hDescend:∀z∉⋃i,P i,z∈closure (jwStrictSublevel G (G z)))
    (hRegular:∀z∉⋃i,P i,(∀j,z≠p j)→jwLowerSectorCertificate G z 1)
    (hCrit:∀j,jwLowerSectorCertificate G (p j) (m j+1))
    (hCP:∀j,0≤G (p j)):
    (∑i,G (a i))-G (a root)≤∑j,(m j:ℝ)*G (p j):=by
  classical
  let U (j:κ):Set ℂ:=jwStrictSublevel G (G (p j))
  let C (j:κ)(i:ι):Set ℂ:=connectedComponentIn (U j) (a i)
  let A (j:κ):Finset ι:=Finset.univ.filter (fun i=>a i∈U j)
  let F (j:κ):Finset (Set ℂ):=(A j).image (C j)
  let J (j:κ):Finset (Set ℂ):=(F j).filter (fun D=>p j∈closure D)
  have hF(j:κ)(D:Set ℂ)(hD:D∈F j):∃i∈A j,D=C j i:=by
    obtain ⟨i,hi,hEq⟩:=Finset.mem_image.mp hD
    exact ⟨i,hi,hEq.symm⟩
  have hJCard(j:κ):(J j).card≤m j+1:=by
    apply jw_lower_sector_incidence (hCrit j)
    intro D hD
    obtain ⟨i,hi,hEq⟩:=hF j D hD
    exact ⟨a i,(Finset.mem_filter.mp hi).2,hEq⟩
  let b (j:κ):Set ℂ:=if h:(J j).Nonempty then Classical.choose h else ∅
  have hb(j:κ)(h:(J j).Nonempty):b j∈J j:=by
    simp only [b,dif_pos h]
    exact Classical.choose_spec h
  have hRep(j:κ)(D:Set ℂ)(hD:D∈J j):∃i∈A j,D=C j i:=
    hF j D (Finset.mem_filter.mp hD).1
  let rep (j:κ)(D:Set ℂ):ι:=if h:D∈J j then Classical.choose (hRep j D h) else root
  have hrep(j:κ)(D:Set ℂ)(hD:D∈J j):
      rep j D∈A j∧D=C j (rep j D):=by
    simp only [rep,dif_pos hD]
    exact Classical.choose_spec (hRep j D hD)
  let E:Finset (Sigma fun _ :κ=>Set ℂ):=
    Finset.univ.sigma (fun j=>(J j).erase (b j))
  let s (e:Sigma fun _ :κ=>Set ℂ):ι:=rep e.1 (b e.1)
  let v (e:Sigma fun _ :κ=>Set ℂ):ι:=rep e.1 e.2
  let w (e:Sigma fun _ :κ=>Set ℂ):ℝ:=G (p e.1)
  have hEdge(e:Sigma fun _ :κ=>Set ℂ)(he:e∈E):
      e.2∈J e.1 ∧ b e.1∈J e.1:=by
    have hM:=Finset.mem_sigma.mp he
    have hJ: e.2∈J e.1:=(Finset.mem_erase.mp hM.2).2
    exact ⟨hJ,hb e.1 ⟨e.2,hJ⟩⟩
  have hW:∀e∈E,0≤w e ∧ G (a (s e))≤w e ∧ G (a (v e))≤w e:=by
    intro e he
    have hB:=hEdge e he
    exact ⟨hCP e.1,((Finset.mem_filter.mp (hrep e.1 _ hB.2).1).2 : G (a (s e))<w e).le,
      ((Finset.mem_filter.mp (hrep e.1 _ hB.1).1).2 : G (a (v e))<w e).le⟩
  have hCut:∀red:ι→Bool,(∃i j,red i≠red j)→∃e∈E,red (s e)≠red (v e):=by
    intro red hRed
    obtain ⟨t,hNo,i,k,hik,hi,hk,hDifferent,z,hZ,hOut,hZi,hZk⟩:=
      jw_first_merge_incidence_nomix hG hProper a P red hRed hPos hA hPclosed hFlat hDisj hBirth hMin hDescend
    have hFound:∃j:κ,z=p j:=by
      by_contra hNoCrit
      let B₁:=connectedComponentIn (jwStrictSublevel G t) (a i)
      let B₂:=connectedComponentIn (jwStrictSublevel G t) (a k)
      let D:Finset (Set ℂ):={B₁,B₂}
      have hLoc:=hRegular z hOut (by push_neg at hNoCrit;exact hNoCrit)
      have hD:∀B∈D,∃x∈jwStrictSublevel G (G z),
          B=connectedComponentIn (jwStrictSublevel G (G z)) x:=by
        intro B hB
        rw [hZ]
        have hEq:B=B₁∨B=B₂:=by simpa [D] using hB
        rcases hEq with rfl|rfl
        · exact ⟨a i,hi,rfl⟩
        · exact ⟨a k,hk,rfl⟩
      have hCount:=jw_lower_sector_incidence hLoc D hD
      have hEq:D.filter (fun B=>z∈closure B)=D:=by
        ext B
        simp only [Finset.mem_filter]
        constructor
        · exact fun h=>h.1
        · intro h
          have hB:B=B₁∨B=B₂:=by simpa [D] using h
          exact ⟨h,hB.elim (fun e=>e.symm ▸ hZi) (fun e=>e.symm ▸ hZk)⟩
      rw [hEq] at hCount
      have hBne:B₁≠B₂:=hDifferent
      have hCard:D.card=2:=by simp [D,hBne]
      omega
    obtain ⟨j,hZj⟩:=hFound
    have ht:G (p j)=t:=hZj ▸ hZ
    have hAi:i∈A j:=by simp [A,U,ht,hi]
    have hAk:k∈A j:=by simp [A,U,ht,hk]
    have hJi:C j i∈J j:=by
      have hFi:C j i∈F j:=Finset.mem_image.mpr ⟨i,hAi,rfl⟩
      refine Finset.mem_filter.mpr ⟨hFi,?_⟩
      rw [←hZj]
      simpa [C,U,ht] using hZi
    have hJk:C j k∈J j:=by
      have hFk:C j k∈F j:=Finset.mem_image.mpr ⟨k,hAk,rfl⟩
      refine Finset.mem_filter.mpr ⟨hFk,?_⟩
      rw [←hZj]
      simpa [C,U,ht] using hZk
    have hSame(i':ι)(hi':C j i'∈J j):red i'=red (rep j (C j i')):=by
      by_contra hne
      have hRepIn:rep j (C j i')∈A j:=(hrep j _ hi').1
      have hRepComp:C j i'=C j (rep j (C j i')):=(hrep j _ hi').2
      have hR0:a (rep j (C j i'))∈C j (rep j (C j i')):=
        mem_connectedComponentIn (Finset.mem_filter.mp hRepIn).2
      have hR:a (rep j (C j i'))∈C j i':=by
        exact (congrArg (fun S:Set ℂ=>a (rep j (C j i'))∈S) hRepComp).mpr hR0
      exact hNo ⟨i',rep j (C j i'),hne,by simpa [C,U,ht] using hR⟩
    have hDiff:red (rep j (C j i))≠red (rep j (C j k)):=by
      rw [←hSame i hJi,←hSame k hJk]
      exact hik
    by_cases hI:red (rep j (b j))=red (rep j (C j i))
    · have hE:red (rep j (b j))≠red (rep j (C j k)):=fun h=>hDiff (hI.symm.trans h)
      have hn:C j k≠b j:=fun h=>hE (by rw [h])
      exact ⟨⟨j,C j k⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_erase.mpr ⟨hn,hJk⟩⟩,hE⟩
    · have hn:C j i≠b j:=fun h=>hI (by rw [h])
      exact ⟨⟨j,C j i⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_erase.mpr ⟨hn,hJi⟩⟩,hI⟩
  letI:Nonempty ι:=⟨root⟩
  have hGconn:=jwWeightedEdgeGraph_connected_of_color E s v hCut
  have hWeight:=jw_weighted_connected_edges E s v (fun i=>G (a i)) w root hGconn hW
  have hEdgeCount(j:κ):((J j).erase (b j)).card≤m j:=by
    by_cases h:(J j).Nonempty
    · rw [Finset.card_erase_of_mem (hb j h)]
      have hC:=hJCard j
      omega
    · have he:J j=∅:=Finset.not_nonempty_iff_eq_empty.mp h
      simp [he]
  have hSum:∑e∈E,w e≤∑j,(m j:ℝ)*G (p j):=by
    unfold E
    rw [Finset.sum_sigma]
    apply Finset.sum_le_sum
    intro j _
    have he:(∑D∈(J j).erase (b j),w ⟨j,D⟩)=
      ((J j).erase (b j)).card * G (p j):=by simp [w]
    rw [he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hEdgeCount j) (hCP j)
  exact hWeight.trans hSum

#print axioms jw_lower_sector_incidence
#print axioms jw_weighted_critical_merge
end Caloric.Actual
