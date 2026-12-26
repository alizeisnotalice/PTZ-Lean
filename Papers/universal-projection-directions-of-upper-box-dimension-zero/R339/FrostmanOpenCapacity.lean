import R339.FrostmanCylinderReplacement
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

abbrev Selection (D:ℕ):=Node D→Bool
def selected {D:ℕ}(a:Selection D):Set (Node D):={v|a v=true}
def asSelection {D:ℕ}(T:Set (Node D)):Selection D:=fun v=>decide (v∈T)
lemma selected_asSelection {D:ℕ}(T:Set (Node D)):selected (asSelection T)=T:=by ext v;simp [selected,asSelection]
def selectionBudget {D:ℕ}(q r:ℝ≥0∞):Set (Selection D):={a|coverCost q (selected a)≤r}
lemma selectionBudget_closed {D:ℕ}(q r:ℝ≥0∞):IsClosed (selectionBudget (D:=D) q r):=by
  have H:selectionBudget (D:=D) q r=⋂F:Finset (Node D),
    {a:Selection D|∑v∈F,(if a v=true then q^v.1 else 0)≤r}:=by
    ext a
    simp only [selectionBudget,coverCost,selected,mem_setOf_eq,Set.mem_iInter]
    rw [ENNReal.tsum_eq_iSup_sum,iSup_le_iff]
    constructor <;> intro h V <;> (convert h V using 1;apply Finset.sum_congr rfl;intro v hv;by_cases hvv:a v=true <;> simp [hvv])
  rw [H]
  apply isClosed_iInter
  intro F
  have hc:Continuous (fun a:Selection D=>∑v∈F,if a v=true then q^v.1 else 0):=
    continuous_finset_sum _ (fun v _=>
      (show Continuous (fun x:Bool=>if x=true then q^v.1 else 0) from continuous_of_discreteTopology).comp (continuous_apply v))
  exact isClosed_le hc continuous_const
def selectionRequirement {D:ℕ}(v:Node D):Set (Selection D):={a|ancestorSatisfied (selected a) v}
lemma selectionRequirement_closed {D:ℕ}(v:Node D):IsClosed (selectionRequirement v):=by
  have H:selectionRequirement v=⋃u∈(ancestors_finite v).toFinset,{a:Selection D|a u=true}:=by
    ext a
    simp only [selectionRequirement,ancestorSatisfied,selected,mem_setOf_eq,Set.mem_iUnion,Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨u,ha,hu⟩
      exact ⟨u,hu,ha⟩
    · rintro ⟨u,hu,ha⟩
      exact ⟨u,ha,hu⟩
  rw [H]
  exact (ancestors_finite v).toFinset.finite_toSet.isClosed_biUnion
    (fun u _=>isClosed_eq (continuous_apply u) continuous_const)

/-- True compact cutset limit: if all finite subfamilies of cylinders
can be covered at cost <r, then the entire union can be covered at
cost ≤r. The limit is a genuine infinite cover, not a formal
assumption of finite-to-infinite compactness. -/
theorem compact_cutset_limit {D:ℕ}{q r:ℝ≥0∞}(hq:uniformWeight D≤q)(T:Set (Node D))
    (h:∀V:Finset (Node D),(↑V:Set (Node D))⊆T→capacity q (coverSet (↑V:Set (Node D)))<r):
    capacity q (coverSet T)≤r:=by
  let B:=selectionBudget (D:=D) q r
  have hB:IsCompact B:=(selectionBudget_closed _ _).isCompact
  let Req: T→Set (Selection D):=fun v=>selectionRequirement v.val
  have hReq:∀v,IsClosed (Req v):=fun v=>selectionRequirement_closed _
  have hFinite:∀V:Finset T,(B∩⋂v∈V,Req v).Nonempty:=by
    intro V
    let W:=V.image Subtype.val
    have hW:(W:Set (Node D))⊆T:=by
      intro w hw
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hw
      exact v.property
    obtain ⟨U,hU,hCost⟩:=capacity_exists_cover q (h W hW)
    have hWCover:∀v∈W,nodeCylinder v⊆coverSet U:=fun v hv ω hω=>
      hU (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hv,hω⟩⟩)
    obtain ⟨Z,hZ,hZCost,hDone⟩:=satisfy_finite_ancestors hq U W hWCover
    refine ⟨asSelection Z,?_ ,?_⟩
    · change coverCost q (selected (asSelection Z))≤r
      rw [selected_asSelection]
      exact hZCost.trans hCost.le
    · apply mem_iInter.mpr
      intro v
      apply mem_iInter.mpr
      intro hv
      change ancestorSatisfied (selected (asSelection Z)) v.val
      rw [selected_asSelection]
      exact hDone _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩)
  obtain ⟨a,haB,haReq⟩:=hB.inter_iInter_nonempty Req hReq hFinite
  have hSub:coverSet T⊆coverSet (selected a):=by
    intro ω hω
    obtain ⟨v,hv⟩:=mem_iUnion.mp hω
    obtain ⟨hvT,hvω⟩:=mem_iUnion.mp hv
    have H:ancestorSatisfied (selected a) v:=mem_iInter.mp haReq ⟨v,hvT⟩
    obtain ⟨u,hu,hA⟩:=H
    exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,ancestor_subset hA hvω⟩⟩
  exact (capacity_le_coverCost q hSub).trans haB

lemma capacity_coverSet_finite {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)(T:Set (Node D)):
    capacity q (coverSet T)=⨆ (V:Finset (Node D)) (_:(↑V:Set (Node D))⊆T),capacity q (coverSet (↑V:Set (Node D))):=by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨r,hrlo,hrhi⟩:=exists_between h
    have hAll:∀V:Finset (Node D),(↑V:Set (Node D))⊆T→capacity q (coverSet (↑V:Set (Node D)))<r:=fun V hV=>
      (le_iSup_of_le V (le_iSup (fun _ : (↑V:Set (Node D))⊆T=>capacity q (coverSet (↑V:Set (Node D)))) hV)).trans_lt hrlo
    exact hrhi.not_le (compact_cutset_limit hq T hAll)
  · exact iSup_le fun V=>iSup_le fun hV=>capacity_mono q (coverSet_mono hV)

lemma nodeCylinder_basis {D:ℕ}(U:Set (Paths D))(hU:IsOpen U){ω:Paths D}(hω:ω∈U):
    ∃n:ℕ,nodeCylinder (nodeOf ω n)⊆U:=by
  have H:U∈nhds ω:=hU.mem_nhds hω
  rw [nhds_pi,Filter.mem_pi'] at H
  obtain ⟨I,V,hV,hSub⟩:=H
  obtain ⟨n,hn⟩:=I.exists_nat_subset_range
  refine ⟨n,?_⟩
  intro ξ hξ
  apply hSub
  intro i hi
  have hh:i<n:=Finset.mem_range.mp (hn (by simpa using hi))
  have hEq:ξ i=ω i:=hξ ⟨i,hh⟩
  rw [hEq]
  exact mem_of_mem_nhds (hV i)

lemma open_eq_coverSet {D:ℕ}(U:Set (Paths D))(hU:IsOpen U):
    U=coverSet {v:Node D|nodeCylinder v⊆U}:=by
  apply subset_antisymm
  · intro ω hω
    obtain ⟨n,hn⟩:=nodeCylinder_basis U hU hω
    exact mem_iUnion.mpr ⟨nodeOf ω n,mem_iUnion.mpr ⟨hn,nodeOf_mem ω n⟩⟩
  · intro ω hω
    obtain ⟨v,hv⟩:=mem_iUnion.mp hω
    obtain ⟨hvU,hvω⟩:=mem_iUnion.mp hv
    exact hvU hvω

lemma finite_coverSet_compact {D:ℕ}(V:Finset (Node D)):IsCompact (coverSet (↑V:Set (Node D))):=
  V.finite_toSet.isCompact_biUnion (fun v _=>(nodeCylinder_closed v).isCompact)

theorem capacity_open_increasing {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)
    (U:ℕ→Set (Paths D))(hU:Monotone U)(hOpen:∀n,IsOpen (U n)):
    capacity q (⋃n,U n)=⨆n,capacity q (U n):=by
  apply le_antisymm
  · let T:Set (Node D):={v|nodeCylinder v⊆⋃n,U n}
    have hEq:(⋃n,U n)=coverSet T:=open_eq_coverSet _ (isOpen_iUnion hOpen)
    rw [hEq,capacity_coverSet_finite hq]
    refine iSup_le fun V=>iSup_le fun hV=>?_
    have hC:coverSet (↑V:Set (Node D))⊆⋃n,U n:=by
      rw [hEq]
      exact coverSet_mono hV
    obtain ⟨I,hI⟩:=(finite_coverSet_compact V).elim_finite_subcover U hOpen hC
    let N:=I.sup id
    have hN:∀i∈I,i≤N:=fun i hi=>Finset.le_sup (f:=id) hi
    have hCN:coverSet (↑V:Set (Node D))⊆U N:=hI.trans (by
      intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      obtain ⟨hiI,hix⟩:=mem_iUnion.mp hi
      exact hU (hN i hiI) hix)
    exact (capacity_mono q hCN).trans (le_iSup (fun n=>capacity q (U n)) N)
  · exact iSup_le fun n=>capacity_mono q (subset_iUnion _ n)
end
end R339.Frostman
