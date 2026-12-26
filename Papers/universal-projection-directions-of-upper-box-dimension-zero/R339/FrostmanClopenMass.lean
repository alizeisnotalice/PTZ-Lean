import R339.FrostmanFlow
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def LevelUnion {D:ℕ}(E:Set (Paths D))(n:ℕ):Prop:=
  ∀ω∈E,nodeCylinder (nodeOf ω n)⊆E
lemma levelUnion_mono_depth {D:ℕ}{E:Set (Paths D)}{n m:ℕ}(h:LevelUnion E n)(hnm:n ≤ m):LevelUnion E m:=by
  intro ω hω
  exact (ancestor_subset (ancestor_of_common (nodeOf_mem ω n) (nodeOf_mem ω m) hnm)).trans (h ω hω)
lemma clopen_levelUnion {D:ℕ}{E:Set (Paths D)}(hE:IsClopen E):∃n,LevelUnion E n:=by
  let T:Set (Node D):={v|nodeCylinder v⊆E}
  have hEq:E=coverSet T:=open_eq_coverSet E hE.2
  have hComp:IsCompact E:=hE.1.isCompact
  have hCover:E⊆⋃v:T,nodeCylinder v.val:=by
    intro ω hω
    have hω':ω∈coverSet T:=hEq ▸ hω
    obtain ⟨v,hv⟩:=mem_iUnion.mp hω'
    obtain ⟨hvT,hvω⟩:=mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨⟨v,hvT⟩,hvω⟩
  obtain ⟨V,hV⟩:=hComp.elim_finite_subcover (fun v:T=>nodeCylinder v.val) (fun v=>nodeCylinder_open _) hCover
  let n:=V.sup (fun v:T=>v.val.1)
  refine ⟨n,?_⟩
  intro ω hω
  obtain ⟨v,hv⟩:=mem_iUnion.mp (hV hω)
  obtain ⟨hvV,hvω⟩:=mem_iUnion.mp hv
  exact (ancestor_subset (ancestor_of_common hvω (nodeOf_mem ω n) (Finset.le_sup (f:=fun v:T=>v.val.1) hvV))).trans v.property

def depthMass {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D))(n:ℕ):ℝ≥0∞:=
  ∑w:Fin n→Word D,if nodeCylinder ⟨n,w⟩⊆E then levelMass q K n w else 0
lemma cylChild_subset_iff {D:ℕ}{E:Set (Paths D)}{n:ℕ}(hE:LevelUnion E n)
    (w:Fin n→Word D)(i:Word D):
    nodeCylinder ⟨n+1,Fin.snoc w i⟩⊆E↔nodeCylinder ⟨n,w⟩⊆E:=by
  constructor
  · intro h
    let α:=nodeExtend (childNode ⟨n,w⟩ i)
    have hα:=nodeExtend_mem (childNode ⟨n,w⟩ i)
    have hαE:=h hα
    have hαw:=ancestor_subset (childNode_ancestor ⟨n,w⟩ i) hα
    have H:=hE α hαE
    have he:nodeOf α n=(⟨n,w⟩:Node D):=nodeOf_eq_of_mem hαw
    rwa [he] at H
  · exact fun h=>(ancestor_subset (childNode_ancestor ⟨n,w⟩ i)).trans h
lemma depthMass_succ {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D)){n:ℕ}(hE:LevelUnion E n):
    depthMass q K E (n+1)=depthMass q K E n:=by
  unfold depthMass
  have H:(∑w:Fin (n+1)→Word D,if nodeCylinder ⟨n+1,w⟩⊆E then levelMass q K (n+1) w else 0)=
    ∑p:(Fin n→Word D)×Word D,if nodeCylinder ⟨n+1,Fin.snoc p.1 p.2⟩⊆E then levelMass q K (n+1) (Fin.snoc p.1 p.2) else 0:=by
    apply Fintype.sum_equiv (initLastEquiv n)
    intro w
    simp [initLastEquiv,Fin.snoc_init_self]
  rw [H,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  simp_rw [cylChild_subset_iff hE w]
  by_cases h:nodeCylinder (⟨n,w⟩:Node D)⊆E
  · simp only [h,if_true]
    exact levelMass_child_sum q K n w
  · simp [h]
lemma depthMass_eq_of_le {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D)){n m:ℕ}(hE:LevelUnion E n)(hnm:n ≤ m):
    depthMass q K E m=depthMass q K E n:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hnm
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [Nat.add_succ,depthMass_succ q K E (levelUnion_mono_depth hE (Nat.le_add_right _ _)),ih (Nat.le_add_right _ _)]

def clopenWeight {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D)):ℝ≥0∞:=
  if h:IsClopen E then depthMass q K E (Nat.find (clopen_levelUnion h)) else 0
lemma clopenWeight_eq {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D))(hE:IsClopen E){n:ℕ}(hN:LevelUnion E n):
    clopenWeight q K E=depthMass q K E n:=by
  rw [clopenWeight,dif_pos hE]
  exact (depthMass_eq_of_le q K E (Nat.find_spec (clopen_levelUnion hE)) (Nat.find_min' _ hN)).symm
lemma clopenWeight_empty {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):clopenWeight q K ∅=0:=by
  rw [clopenWeight_eq q K ∅ isClopen_empty (n:=0) (fun ω h=>h.elim)]
  unfold depthMass
  apply Finset.sum_eq_zero
  intro w _
  have H:¬nodeCylinder (⟨0,w⟩:Node D)⊆∅:=fun h=>h (nodeExtend_mem _)
  simp [H]
lemma clopenWeight_cylinder {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):
    clopenWeight q K (nodeCylinder v)=levelMass q K v.1 v.2:=by
  have hU:LevelUnion (nodeCylinder v) v.1:=by
    intro ω hω
    rw [nodeOf_eq_of_mem hω]
  rw [clopenWeight_eq q K _ ⟨nodeCylinder_closed v,nodeCylinder_open v⟩ hU]
  unfold depthMass
  have H:∀w:Fin v.1→Word D,nodeCylinder ⟨v.1,w⟩⊆nodeCylinder v↔w=v.2:=by
    intro w
    constructor
    · intro h
      have h₁:=nodeOf_eq_of_mem (nodeExtend_mem (⟨v.1,w⟩:Node D))
      have h₂:=nodeOf_eq_of_mem (h (nodeExtend_mem _))
      have he:(⟨v.1,w⟩:Node D)=v:=h₁.symm.trans h₂
      cases v
      simp_all
    · intro h
      subst w
      cases v
      exact le_rfl
  simp_rw [H]
  simp

lemma clopenWeight_union {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)){E F:Set (Paths D)}
    (hE:IsClopen E)(hF:IsClopen F)(hDis:Disjoint E F):
    clopenWeight q K (E∪F)=clopenWeight q K E+clopenWeight q K F:=by
  obtain ⟨n,hn⟩:=clopen_levelUnion hE
  obtain ⟨m,hm⟩:=clopen_levelUnion hF
  let N:=max n m
  have hEN:LevelUnion E N:=levelUnion_mono_depth hn (le_max_left n m)
  have hFN:LevelUnion F N:=levelUnion_mono_depth hm (le_max_right n m)
  have hEF:LevelUnion (E∪F) N:=by
    intro ω hω
    rcases hω with h|h
    · exact (hEN ω h).trans subset_union_left
    · exact (hFN ω h).trans subset_union_right
  rw [clopenWeight_eq q K _ (hE.union hF) hEF,clopenWeight_eq q K _ hE hEN,
    clopenWeight_eq q K _ hF hFN]
  unfold depthMass
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  let v:Node D:=⟨N,w⟩
  have H:nodeCylinder v⊆E∪F↔nodeCylinder v⊆E∨nodeCylinder v⊆F:=by
    constructor
    · intro h
      let α:=nodeExtend v
      have hα:=nodeExtend_mem v
      rcases h hα with h|h
      · exact Or.inl (nodeOf_eq_of_mem hα ▸ hEN α h)
      · exact Or.inr (nodeOf_eq_of_mem hα ▸ hFN α h)
    · rintro (h|h)
      · exact h.trans subset_union_left
      · exact h.trans subset_union_right
  have hNE:¬(nodeCylinder v⊆E∧nodeCylinder v⊆F):=fun h=>
    (Set.disjoint_left.mp hDis (h.1 (nodeExtend_mem v))) (h.2 (nodeExtend_mem v))
  change (if nodeCylinder v⊆E∪F then _ else _) = (if nodeCylinder v⊆E then _ else _)+(if nodeCylinder v⊆F then _ else _)
  rw [H]
  by_cases h1:nodeCylinder v⊆E
  · have h2:¬nodeCylinder v⊆F:=fun h=>hNE ⟨h1,h⟩
    simp [h1,h2]
  · by_cases h2:nodeCylinder v⊆F <;> simp [h1,h2]

end
end R339.Frostman
