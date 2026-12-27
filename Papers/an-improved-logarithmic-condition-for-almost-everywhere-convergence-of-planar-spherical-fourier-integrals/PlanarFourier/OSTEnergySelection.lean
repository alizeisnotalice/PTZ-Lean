import PlanarFourier.OSTEnergyGeometry
namespace PlanarFourier.OST
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

def energyGood {ρ:TreeClass}(S:Finset (MultiTile ρ))(M:ℤ)
    (c:MultiTile ρ→ℝ)(e:ℝ)(T:TreeTop):Prop:=
  T.admissible M ∧ (e/2)^2*T.len<∑ P∈lTree S T,c P

def EnergyForest {ρ:TreeClass}(S:Finset (MultiTile ρ))(M:ℤ)
    (c:MultiTile ρ→ℝ)(e:ℝ)(L:List (ForestStep (MultiTile ρ) TreeTop)):Prop:=
  (∀ a∈L,a.top.admissible M ∧ a.core.Nonempty ∧ a.core⊆a.removed ∧ a.removed⊆S ∧
    (e/2)^2*a.top.len<∑ P∈a.core,c P ∧
    (∀ P∈a.core,treeMember P a.top ∧ lOverlaps P a.top) ∧
    (∀ P∈a.removed,treeMember P a.top)) ∧
  L.Pairwise (fun a b=>b.top.freq≤a.top.freq ∧ Disjoint a.removed b.removed ∧
    ∀ P∈b.removed,¬treeMember P a.top)

theorem actual_energy_greedy {ρ:TreeClass}(S:Finset (MultiTile ρ))(L M:ℤ)
    (c:MultiTile ρ→ℝ)(e:ℝ)(he:0<e)(hc:∀ P,0≤c P)
    (hL:∀ P∈S,L≤P.time.scale):
    ∃ B:List (ForestStep (MultiTile ρ) TreeTop),
      EnergyForest S M c e B ∧ energyBound (S\forestRemoved B) M c (e/2) := by
  classical
  let U:=topUniverse L M
  let good (R:Finset (MultiTile ρ))(T:TreeTop):Prop:=energyGood R M c e T
  let core (T:TreeTop)(P:MultiTile ρ):Prop:=treeMember P T∧lOverlaps P T
  let del (T:TreeTop)(P:MultiTile ρ):Prop:=treeMember P T
  have hm : ∀ {A B:Finset (MultiTile ρ)}, A⊆B→∀ t,good A t→good B t:=by
    intro A B h t ht
    exact ⟨ht.1,ht.2.trans_le (sum_le_sum_of_subset_of_nonneg (lTree_subset h t) (fun _ _ _=>hc _))⟩
  have hCoreEq (R:Finset (MultiTile ρ))(T:TreeTop):
      @Finset.filter (MultiTile ρ) (core T) (fun p=>Classical.propDecidable (core T p)) R=lTree R T:=by
    ext P
    simp only [Finset.mem_filter,mem_lTree,core]
  have hDelEq (R:Finset (MultiTile ρ))(T:TreeTop):
      @Finset.filter (MultiTile ρ) (del T) (fun p=>Classical.propDecidable (del T p)) R=fullTree R T:=by
    ext P
    simp only [Finset.mem_filter,mem_fullTree,del]
  have hC : ∀ R T,good R T→
      (@Finset.filter (MultiTile ρ) (core T) (fun p=>Classical.propDecidable (core T p)) R).Nonempty:=by
    intro R T h
    rw [hCoreEq]
    by_contra! hne
    have hh : lTree R T=∅:=not_nonempty_iff_eq_empty.mp hne
    have h' := h.2
    rw [hh,sum_empty] at h'
    exact (not_lt_of_ge (mul_nonneg (sq_nonneg _) T.len_pos.le)) h'
  obtain ⟨B,hB,hPair,hStop⟩:=actual_greedy_region U TreeTop.freq good core del hm hC
    (fun T P h=>h.1) S
  refine ⟨B,⟨?_,hPair⟩,?_⟩
  · intro a ha
    obtain ⟨hu,hne,hsub,hrem,R,hR,hgood,hc',hd'⟩:=hB a ha
    refine ⟨hgood.1,hne,hsub,hrem,?_,?_,?_⟩
    · rw [hc',hCoreEq]
      exact hgood.2
    · intro P hP
      rw [hc',hCoreEq] at hP
      exact (mem_lTree.mp hP).2
    · intro P hP
      rw [hd',hDelEq] at hP
      exact (mem_fullTree.mp hP).2
  · intro T hT
    apply le_of_not_gt
    intro hh
    have hG:good (S\forestRemoved B) T:=⟨hT,hh⟩
    have hne:lTree (S\forestRemoved B) T |>.Nonempty:=by
      rw [←hCoreEq]
      exact hC _ _ hG
    have hNE:(fullTree (S\forestRemoved B) T).Nonempty:=hne.mono (by
      intro P hP;exact mem_fullTree.mpr ⟨(mem_lTree.mp hP).1,(mem_lTree.mp hP).2.1⟩)
    exact hStop T (any_nonempty_top_in_universe (fun P hp=>hL P (mem_sdiff.mp hp).1) hT hNE) hG

lemma pairwise_member_or_reverse {X:Type*}{r:X→X→Prop}{L:List X}
    (h:L.Pairwise r){a b:X}(ha:a∈L)(hb:b∈L)(hne:a≠b):r a b∨r b a:=by
  induction L with
  | nil=>simp at ha
  | cons x L ih=>
    have hd:=List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hea|ha'
    · subst a
      rcases List.mem_cons.mp hb with heb|hb'
      · subst b
        exact (hne rfl).elim
      · exact Or.inl (hd.1 _ hb')
    · rcases List.mem_cons.mp hb with heb|hb'
      · subst b
        exact Or.inr (hd.1 _ ha')
      · exact ih hd.2 ha' hb' 

lemma energyForest_core_disjoint_pair {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}
    {c:MultiTile ρ→ℝ}{e:ℝ}{B:List (ForestStep (MultiTile ρ) TreeTop)}
    (h:EnergyForest S M c e B){a b:ForestStep (MultiTile ρ) TreeTop}
    (ha:a∈B)(hb:b∈B)(hne:a≠b):Disjoint a.core b.core:=by
  have hrel:=pairwise_member_or_reverse h.2 ha hb hne
  have hd:Disjoint a.removed b.removed:=hrel.elim (fun h=>h.2.1) (fun h=>h.2.1.symm)
  exact Disjoint.mono (h.1 a ha).2.2.1 (h.1 b hb).2.2.1 hd

/-- All unordered pairs of genuine *distinct* selected steps satisfy
the strict-time energy geometry, in the order dictated by priority. -/
theorem energyForest_cross_pair {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}
    {c:MultiTile ρ→ℝ}{e:ℝ}{B:List (ForestStep (MultiTile ρ) TreeTop)}
    (hS:separated S)(h:EnergyForest S M c e B)
    {a b:ForestStep (MultiTile ρ) TreeTop}(ha:a∈B)(hb:b∈B)
    {P Q:MultiTile ρ}(hP:P∈a.core)(hQ:Q∈b.core)
    (hLt:Q.time.len<P.time.len)
    (hInter:(packetBand P∩packetBand Q).Nonempty):
    Disjoint Q.time.cell a.top.time.cell:=by
  have ha' := h.1 a ha
  have hb' := h.1 b hb
  have hpS:=ha'.2.2.2.1 (ha'.2.2.1 hP)
  have hqS:=hb'.2.2.2.1 (hb'.2.2.1 hQ)
  have hpO:treeMember P a.top∧lOverlaps P a.top:=ha'.2.2.2.2.2.1 P hP
  have hqO:treeMember Q b.top∧lOverlaps Q b.top:=hb'.2.2.2.2.2.1 Q hQ
  have hfreq:=energy_top_priority hS hpS hqS hpO.2 hqO.2 hLt hInter
  have hrel : (b.top.freq≤a.top.freq ∧ Disjoint a.removed b.removed ∧
      ∀ P∈b.removed,¬treeMember P a.top)∨
      (a.top.freq≤b.top.freq ∧ Disjoint b.removed a.removed ∧
      ∀ P∈a.removed,¬treeMember P b.top) := by
    exact pairwise_member_or_reverse h.2 ha hb (fun he=>hfreq.ne (by rw [he]))
  have hdel:¬treeMember Q a.top:=by
    rcases hrel with hAB|hBA
    · exact hAB.2.2 Q (hb'.2.2.1 hQ)
    · exact ((not_le_of_gt hfreq) hBA.1).elim
  exact energy_cross_disjoint hS hpS hqS hpO.1 hpO.2 hqO.2 hLt hInter hdel

end
end PlanarFourier.OST
