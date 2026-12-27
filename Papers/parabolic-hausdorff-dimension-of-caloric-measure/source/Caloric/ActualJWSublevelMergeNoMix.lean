import Caloric.ActualJWSublevelMerge

/-! Same proved first-mixing construction, additionally retaining
the exact no-strict-mix fact from its infimum level. Old verified
module is unchanged. Source-only. -/
noncomputable section
open scoped Topology Classical
namespace Caloric.Actual
open Set Filter Metric
set_option maxHeartbeats 4000000

theorem jw_first_merge_incidence_nomix {ι:Type*}[Fintype ι]
    {G:ℂ→ℝ}(hG:Continuous G)(hProper:∀t:ℝ,IsCompact {z|G z≤t})
    (a:ι→ℂ)(P:ι→Set ℂ)(red:ι→Bool)(hRed:∃i j,red i≠red j)
    (hPos:∀i,0≤G (a i))(hA:∀i,a i∈P i)(hPclosed:∀i,IsClosed (P i))
    (hFlat:∀i,∀z∈P i,G z=G (a i))(hDisj:Pairwise (fun i j=>Disjoint (P i) (P j)))
    (hBirth:∀i,Disjoint (P i) (closure (jwStrictSublevel G (G (a i)))))
    (hMin:∀y:ℂ,IsLocalMin G y→∃i:ι,∃Q:Set ℂ,
      IsPreconnected Q∧y∈Q∧a i∈Q∧∀z∈Q,G z=G y)
    (hDescend:∀z∉⋃i,P i,z∈closure (jwStrictSublevel G (G z))):
    ∃t:ℝ,¬jwMixedSublevel G a red t ∧ ∃i j,red i≠red j∧
      a i∈jwStrictSublevel G t∧a j∈jwStrictSublevel G t∧
      connectedComponentIn (jwStrictSublevel G t) (a i)≠
        connectedComponentIn (jwStrictSublevel G t) (a j)∧
      ∃z, G z=t∧z∉⋃k,P k∧
        z∈closure (connectedComponentIn (jwStrictSublevel G t) (a i))∧
        z∈closure (connectedComponentIn (jwStrictSublevel G t) (a j)):=by
  obtain ⟨t,hNo,hYes⟩:=jw_first_mixing_height hG hRed hPos
  let C (i:ι):Set ℂ:=closure (connectedComponentIn (jwStrictSublevel G t) (a i))
  let D (i:ι):Set ℂ:=C i∪(if G (a i)=t then P i else ∅)
  let B (i:ι):Set ℂ:=D i∪{a i}
  have hCC(i:ι):C i⊆{z|G z≤t}:=closure_minimal
    (fun z hz=>(show G z<t from connectedComponentIn_subset _ _ hz).le)
    (isClosed_le hG continuous_const)
  have hDC(i:ι):D i⊆{z|G z≤t}:=by
    intro z hz
    rcases hz with hz|hz
    · exact hCC i hz
    · split at hz
      next h=>exact (hFlat i z hz).trans_le h.le
      next h=>exact False.elim (by simpa using hz)
  have hClosed(i:ι):IsClosed (B i):=by
    apply IsClosed.union _ isClosed_singleton
    apply isClosed_closure.union
    split <;> simp [hPclosed]
  have hCover:{z|G z≤t}⊆⋃i,D i:=by
    intro z hz
    by_cases hLow:G z<t
    · have hIn:z∈closure (jwStrictSublevel G t):=subset_closure hLow
      rw [jw_sublevel_closure_anchored hG a (hProper t) hMin] at hIn
      obtain ⟨i,hi⟩:=mem_iUnion.mp hIn
      exact mem_iUnion.mpr ⟨i,Or.inl hi⟩
    · have he:G z=t:=le_antisymm hz (le_of_not_gt hLow)
      by_cases hIn:z∈⋃i,P i
      · obtain ⟨i,hi⟩:=mem_iUnion.mp hIn
        have hE:G (a i)=t:=(hFlat i z hi).symm.trans he
        exact mem_iUnion.mpr ⟨i,Or.inr (by simpa [hE] using hi)⟩
      · have hh:=hDescend z hIn
        rw [he,jw_sublevel_closure_anchored hG a (hProper t) hMin] at hh
        obtain ⟨i,hi⟩:=mem_iUnion.mp hh
        exact mem_iUnion.mpr ⟨i,Or.inl hi⟩
  have hAnchor(i:ι)(hi:G (a i)≤t):a i∈D i:=by
    rcases lt_or_eq_of_le hi with h|h
    · exact Or.inl (subset_closure (mem_connectedComponentIn h))
    · exact Or.inr (by simp [h,hA i])
  -- A cross-color B intersection can only come from two C pieces.
  have hCross(i j:ι)(hij:red i≠red j){z:ℂ}(hi:z∈B i)(hj:z∈B j):
      ∃w,w∈C i∧w∈C j:=by
    have hij':i≠j:=fun h=>hij (congrArg red h)
    have hDD:∀w∈D i,∀w'∈D j,w=w'→w∈C i∧w∈C j:=by
      intro w hi w' hj he
      subst w'
      rcases hi with hi|hi <;> rcases hj with hj|hj
      · exact ⟨hi,hj⟩
      · split at hj
        next h=>exact False.elim ((Set.disjoint_left.mp (hBirth j)) hj
          (h.symm ▸ (closure_mono (connectedComponentIn_subset (jwStrictSublevel G t) (a i)) hi)))
        next _=>exact False.elim (by simpa using hj)
      · split at hi
        next h=>exact False.elim ((Set.disjoint_left.mp (hBirth i)) hi
          (h.symm ▸ (closure_mono (connectedComponentIn_subset (jwStrictSublevel G t) (a j)) hj)))
        next _=>exact False.elim (by simpa using hi)
      · split at hi <;> split at hj
        · exact False.elim (Set.disjoint_left.mp (hDisj hij') hi hj)
        all_goals simp_all
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact ⟨z,hDD z hi z hj rfl⟩
    · have he:z=a j:=hj
      have hjD:a j∈D j:=hAnchor j (he ▸ hDC i hi)
      exact ⟨z,hDD z hi (a j) hjD he⟩
    · have he:z=a i:=hi
      have hiD:a i∈D i:=hAnchor i (he ▸ hDC j hj)
      exact ⟨a i,hDD (a i) hiD z hj he.symm⟩
    · have he:a i=a j:=hi.symm.trans hj
      exact False.elim (Set.disjoint_left.mp (hDisj hij') (hA i) (he.symm ▸ hA j))
  have hInc:∃i j,red i≠red j∧∃z,z∈C i∧z∈C j:=by
    by_contra hNoInc
    let L:=(⋃i∈{i|red i=true},B i)
    let R:=(⋃i∈{i|red i=false},B i)
    have hL:IsClosed L:=Set.Finite.isClosed_biUnion (Set.toFinite _) (fun i _=>hClosed i)
    have hR:IsClosed R:=Set.Finite.isClosed_biUnion (Set.toFinite _) (fun i _=>hClosed i)
    have hLR:Disjoint L R:=by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨i,hi⟩:=mem_iUnion.mp hz
      obtain ⟨hri,hzi⟩:=mem_iUnion.mp hi
      obtain ⟨j,hj⟩:=mem_iUnion.mp hz'
      obtain ⟨hrj,hzj⟩:=mem_iUnion.mp hj
      have hne:red i≠red j:=by simp only [mem_setOf_eq] at hri hrj; simp [hri,hrj]
      exact hNoInc ⟨i,j,hne,hCross i j hne hzi hzj⟩
    obtain ⟨O₁,O₂,hO₁,hO₂,hLO,hRO,hOO⟩:=normal_separation hL hR hLR
    have hSub:{z|G z≤t}⊆O₁∪O₂:=by
      intro z hz
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hCover hz)
      cases hc:red i
      · exact Or.inr (hRO (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hc,Or.inl hi⟩⟩))
      · exact Or.inl (hLO (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hc,Or.inl hi⟩⟩))
    obtain ⟨d,hd,hD⟩:=jw_proper_sublevel_neighborhood hG hProper (hO₁.union hO₂) hSub
    obtain ⟨i,j,hij,hJ⟩:=hYes (t+d) (by linarith)
    let E:=connectedComponentIn (jwStrictSublevel G (t+d)) (a i)
    have hI:a i∈E:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨a j,hJ⟩)
    have hEO:E⊆O₁∪O₂:=fun z hz=>hD (show G z<t+d from connectedComponentIn_subset _ _ hz).le
    have hLeft:(E∩O₁).Nonempty:=by
      cases hi:red i <;> cases hj:red j
      · exact False.elim (hij (hi.trans hj.symm))
      · exact ⟨a j,hJ,hLO (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,Or.inr rfl⟩⟩)⟩
      · exact ⟨a i,hI,hLO (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,Or.inr rfl⟩⟩)⟩
      · exact False.elim (hij (hi.trans hj.symm))
    have hRight:(E∩O₂).Nonempty:=by
      cases hi:red i <;> cases hj:red j
      · exact False.elim (hij (hi.trans hj.symm))
      · exact ⟨a i,hI,hRO (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,Or.inr rfl⟩⟩)⟩
      · exact ⟨a j,hJ,hRO (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,Or.inr rfl⟩⟩)⟩
      · exact False.elim (hij (hi.trans hj.symm))
    have hPC:IsPreconnected E:=isPreconnected_connectedComponentIn
    obtain ⟨w,hw⟩:=hPC O₁ O₂ hO₁ hO₂ hEO hLeft hRight
    exact Set.disjoint_left.mp hOO hw.2.1 hw.2.2
  obtain ⟨i,j,hij,z,hzi,hzj⟩:=hInc
  have hi:a i∈jwStrictSublevel G t:=by
    by_contra hh
    have he:connectedComponentIn (jwStrictSublevel G t) (a i)=∅:=connectedComponentIn_eq_empty hh
    simp [C,he] at hzi
  have hj:a j∈jwStrictSublevel G t:=by
    by_contra hh
    have he:connectedComponentIn (jwStrictSublevel G t) (a j)=∅:=connectedComponentIn_eq_empty hh
    simp [C,he] at hzj
  have hDifferent:connectedComponentIn (jwStrictSublevel G t) (a i)≠
      connectedComponentIn (jwStrictSublevel G t) (a j):=by
    intro he
    exact hNo ⟨i,j,hij,he.symm ▸ mem_connectedComponentIn hj⟩
  have hzT:¬G z<t:=by
    intro hz
    have hU:IsOpen (jwStrictSublevel G t):=isOpen_lt hG continuous_const
    have hzi':=jw_component_closure_inter_open hU ⟨hzi,hz⟩
    have hzj':=jw_component_closure_inter_open hU ⟨hzj,hz⟩
    exact hDifferent ((connectedComponentIn_eq hzi').trans (connectedComponentIn_eq hzj').symm)
  have hZ:G z=t:=le_antisymm (hCC i hzi) (le_of_not_gt hzT)
  have hzOut:z∉⋃k,P k:=by
    intro hz
    obtain ⟨k,hk⟩:=mem_iUnion.mp hz
    have hE:G (a k)=t:=(hFlat k z hk).symm.trans hZ
    exact Set.disjoint_left.mp (hBirth k) hk
      (hE.symm ▸ (closure_mono (connectedComponentIn_subset (jwStrictSublevel G t) (a i)) hzi))
  exact ⟨t,hNo,i,j,hij,hi,hj,hDifferent,z,hZ,hzOut,hzi,hzj⟩

#print axioms jw_first_merge_incidence_nomix
end Caloric.Actual
