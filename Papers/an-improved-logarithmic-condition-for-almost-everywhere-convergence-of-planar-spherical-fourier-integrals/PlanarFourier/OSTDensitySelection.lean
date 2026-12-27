import PlanarFourier.OSTDensityPacking
namespace PlanarFourier.OST
open Set Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section

def densityDeleteRegion {ρ:TreeClass}(T:TreeTop)(P:MultiTile ρ):Prop:=
  treeMember P T∨treeMember P (T.shift 1)∨treeMember P (T.shift (-1))

def densityResidual {ρ:TreeClass}(S:Finset (MultiTile ρ))(A:Finset TreeTop):Finset (MultiTile ρ):=
  S.filter (fun P=>∀ T∈A,¬densityDeleteRegion T P)

def densityTopSet (A:Finset TreeTop):Finset TreeTop:=
  A∪A.image (fun T=>T.shift 1)∪A.image (fun T=>T.shift (-1))

lemma densityResidual_subset {ρ:TreeClass}(S:Finset (MultiTile ρ))(A:Finset TreeTop):
    densityResidual S A⊆S:=filter_subset _ _
lemma densityResidual_insert {ρ:TreeClass}(S:Finset (MultiTile ρ))(A:Finset TreeTop)(T:TreeTop):
    densityResidual S (insert T A)=densityResidual (S.filter (fun P=>¬densityDeleteRegion T P)) A:=by
  ext P;simp [densityResidual];tauto

/-- Actual maximal-length density selection, selecting only true
admissible top-data with a nonempty actual full tree. Pairwise
disjointness follows from the closed analytic selection region,
not a separately assumed packing inequality. -/
theorem density_greedy_disjoint {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))
    (L M:ℤ)(E:Set ℝ)(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q d:ℝ)
    (hL:∀ P∈S,L≤P.time.scale):
    ∃ A:Finset TreeTop,
      (∀ T∈A,T.admissible M ∧ (fullTree S T).Nonempty ∧ ENNReal.ofReal (d*T.len)<densityMass T E ξ a q) ∧
      (A:Set TreeTop).PairwiseDisjoint TreeTop.phase ∧
      cutoffDensityBound (densityResidual S A) M E ξ a q d:=by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let W:Finset TreeTop:=(topUniverse L M).filter (fun T=>
      T.admissible M ∧ (fullTree S T).Nonempty ∧ ENNReal.ofReal (d*T.len)<densityMass T E ξ a q)
    by_cases hW:W.Nonempty
    · obtain ⟨T,hT,hmax⟩:=W.exists_max_image TreeTop.len hW
      have hG := (mem_filter.mp hT).2
      let R:=S.filter (fun P=>¬densityDeleteRegion T P)
      have hR:R⊂S:=by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨filter_subset _ _,?_⟩
        obtain ⟨P,hP⟩:=hG.2.1
        intro he
        have hpR:P∈R:=he.symm ▸ (mem_fullTree.mp hP).1
        exact (mem_filter.mp hpR).2 (Or.inl (mem_fullTree.mp hP).2)
      obtain ⟨A,hA,hAD,hStop⟩:=ih R hR (fun P hP=>hL P (mem_filter.mp hP).1)
      refine ⟨insert T A,?_,?_,?_⟩
      · intro U hU
        rcases mem_insert.mp hU with rfl|hU
        · exact hG
        · have h:=hA U hU
          exact ⟨h.1,h.2.1.mono (fullTree_subset (filter_subset _ _) U),h.2.2⟩
      · intro U hU V hV hne
        have hDis (U:TreeTop)(hU:U∈A):Disjoint T.phase U.phase:=by
          have h:=hA U hU
          obtain ⟨P,hP⟩:=h.2.1
          have hu:(fullTree S U).Nonempty:=h.2.1.mono (fullTree_subset (filter_subset _ _) U)
          have hU' : U∈W:=mem_filter.mpr ⟨any_nonempty_top_in_universe hL h.1 hu,h.1,hu,h.2.2⟩
          apply Set.disjoint_left.mpr
          intro w hwT hwU
          have hh:=intersecting_top_removed (hmax U hU') ⟨w,hwT,hwU⟩ (mem_fullTree.mp hP).2
          exact (mem_filter.mp (mem_fullTree.mp hP).1).2 hh
        change U∈insert T A at hU
        change V∈insert T A at hV
        rcases mem_insert.mp hU with heU|hUA
        · subst U
          rcases mem_insert.mp hV with heV|hVA
          · subst V
            exact (hne rfl).elim
          · exact hDis V hVA
        · rcases mem_insert.mp hV with heV|hVA
          · subst V
            exact (hDis U hUA).symm
          · exact hAD hUA hVA hne
      · rw [densityResidual_insert]
        exact hStop
    · refine ⟨∅,by simp,by simp,?_⟩
      intro T hT hne
      have he:densityResidual S ∅=S:=by ext P;simp [densityResidual]
      rw [he] at hne
      by_contra! hdens
      exact hW ⟨T,mem_filter.mpr ⟨any_nonempty_top_in_universe hL hT hne,hT,hne,hdens⟩⟩

/-- Full actual density lowering plus original total top length
bound. It retains exact shifted trees, not merely a scalar forest. -/
theorem actual_density_selection {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))
    (L M:ℤ)(E:Set ℝ)(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q d:ℝ)
    (hL:∀ P∈S,L≤P.time.scale)(hB:∀ P∈S,P.bounded M)
    (hξ:∀ i,Measurable (ξ i))(ha:∀ i,Measurable (a i))
    (hbudget:∀ x,∑ i:Fin N,‖a i x‖^q≤1)(hd:0<d):
    ∃ A:Finset TreeTop,(∀ T∈densityTopSet A,T.admissible M) ∧
      (∑ T∈densityTopSet A,ENNReal.ofReal T.len)≤(24576:ℝ≥0∞)*(ENNReal.ofReal d)⁻¹*volume E ∧
      cutoffDensityBound (densityResidual S A) M E ξ a q d:=by
  obtain ⟨A,hA,hAD,hStop⟩:=density_greedy_disjoint S L M E ξ a q d hL
  have hlen:=disjoint_density_packing A E ξ a q d hξ ha hbudget hd hAD (fun T hT=>(hA T hT).2.2)
  have hadd (T:TreeTop)(hT:T∈A)(j:ℤ)(hj:|j|≤1):(T.shift j).admissible M:=by
    obtain ⟨P,hP⟩:=(hA T hT).2.1
    exact top_shift_admissible (hB P (mem_fullTree.mp hP).1) (hA T hT).1 (mem_fullTree.mp hP).2 j hj
  refine ⟨A,?_,?_,hStop⟩
  · intro T hT
    unfold densityTopSet at hT
    rcases mem_union.mp hT with hT|hT
    · rcases mem_union.mp hT with hT|hT
      · exact (hA T hT).1
      · obtain ⟨U,hU,rfl⟩:=mem_image.mp hT
        exact hadd U hU 1 (by norm_num)
    · obtain ⟨U,hU,rfl⟩:=mem_image.mp hT
      exact hadd U hU (-1) (by norm_num)
  · have hshift (j:ℤ):
      (∑ T∈A.image (fun U=>U.shift j),ENNReal.ofReal T.len)≤∑ T∈A,ENNReal.ofReal T.len:=by
      calc
        _≤∑ U∈A,ENNReal.ofReal (U.shift j).len:=Finset.sum_image_le_of_nonneg (g:=fun U:TreeTop=>U.shift j) (f:=fun T:TreeTop=>ENNReal.ofReal T.len) (fun _ _=>zero_le _)
        _=_:=rfl
    unfold densityTopSet
    calc
      _≤(∑ T∈A,ENNReal.ofReal T.len)+(∑ T∈A.image (fun U=>U.shift 1),ENNReal.ofReal T.len)+
        (∑ T∈A.image (fun U=>U.shift (-1)),ENNReal.ofReal T.len):=by
        have hUnion (V W:Finset TreeTop):
          (∑ T∈V∪W,ENNReal.ofReal T.len)≤(∑ T∈V,ENNReal.ofReal T.len)+(∑ T∈W,ENNReal.ofReal T.len):=by
          have he : (∑ T∈V∪W,ENNReal.ofReal T.len)+(∑ T∈V∩W,ENNReal.ofReal T.len)=
              (∑ T∈V,ENNReal.ofReal T.len)+(∑ T∈W,ENNReal.ofReal T.len):=Finset.sum_union_inter
          rw [←he]
          exact le_add_of_nonneg_right (zero_le _)
        exact (hUnion _ _).trans (add_le_add_right (hUnion _ _) _)
      _≤_:=add_le_add (add_le_add hlen ((hshift 1).trans hlen)) ((hshift (-1)).trans hlen)
      _=_:=by
        have hnum:(8192:ℝ≥0∞)+8192+8192=24576:=by exact_mod_cast (show (8192:ℕ)+8192+8192=24576 by decide)
        simp only [mul_assoc]
        rw [←add_mul,←add_mul,hnum]

lemma densityRemoved_covered {ρ:TreeClass}{S:Finset (MultiTile ρ)}{A:Finset TreeTop}
    {P:MultiTile ρ}(hP:P∈S)(hout:P∉densityResidual S A):
    ∃ T∈densityTopSet A,P∈fullTree S T:=by
  classical
  have h:¬∀ T∈A,¬densityDeleteRegion T P:=by
    intro h
    exact hout (mem_filter.mpr ⟨hP,h⟩)
  push_neg at h
  obtain ⟨T,hT,hmem⟩:=h
  rcases hmem with hmem|hmem|hmem
  · exact ⟨T,mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hT))),mem_fullTree.mpr ⟨hP,hmem⟩⟩
  · exact ⟨T.shift 1,mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image_of_mem _ hT)))),mem_fullTree.mpr ⟨hP,hmem⟩⟩
  · exact ⟨T.shift (-1),mem_union.mpr (Or.inr (mem_image_of_mem _ hT)),mem_fullTree.mpr ⟨hP,hmem⟩⟩

end
end PlanarFourier.OST
