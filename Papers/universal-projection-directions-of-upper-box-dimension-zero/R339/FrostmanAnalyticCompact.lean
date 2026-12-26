import R339.FrostmanAnalyticPruning
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

def boundedBaire (B:ℕ→ℕ):Set (ℕ→ℕ):={α|∀i,α i≤B i}
lemma boundedBaire_compact (B:ℕ→ℕ):IsCompact (boundedBaire B):=by
  have H:boundedBaire B=Set.pi univ (fun i=>Set.Icc 0 (B i)):=by ext α;simp [boundedBaire,Set.mem_pi,Pi.le_def]
  rw [H]
  exact isCompact_univ_pi fun i=>(Set.finite_Icc 0 (B i)).isCompact
lemma boundedBaire_extend {n:ℕ}{B:ℕ→ℕ}{w:Fin n→ℕ}(hw:w∈finiteBaireWords B n):
    ∃α∈boundedBaire B,α∈baireCyl w:=by
  let α:ℕ→ℕ:=fun i=>if h:i<n then w ⟨i,h⟩ else 0
  refine ⟨α,?_ ,?_⟩
  · intro i
    by_cases h:i<n
    · simpa [α,h] using finiteBaireWords_mem.mp hw ⟨i,h⟩
    · simp [α,h]
  · intro i
    simp [α,i.isLt]

lemma baireCyl_open {n:ℕ}(w:Fin n→ℕ):IsOpen (baireCyl w):=by
  have H:baireCyl w=⋂i:Fin n,{α:ℕ→ℕ|α i.val=w i}:=by ext α;simp [baireCyl]
  rw [H]
  apply isOpen_iInter_of_finite
  intro i
  change IsOpen ((fun α:ℕ→ℕ=>α i.val) ⁻¹' ({w i}:Set ℕ))
  exact (isOpen_discrete _).preimage (continuous_apply i.val)
lemma baireCyl_basis (U:Set (ℕ→ℕ))(hU:IsOpen U){α:ℕ→ℕ}(hα:α∈U):
    ∃n:ℕ,baireCyl (fun i:Fin n=>α i.val)⊆U:=by
  have H:U∈nhds α:=hU.mem_nhds hα
  rw [nhds_pi,Filter.mem_pi'] at H
  obtain ⟨I,V,hV,hSub⟩:=H
  obtain ⟨n,hn⟩:=I.exists_nat_subset_range
  refine ⟨n,?_⟩
  intro β hβ
  apply hSub
  intro i hi
  have hh:i<n:=Finset.mem_range.mp (hn (by simpa using hi))
  have hEq:β i=α i:=hβ ⟨i,hh⟩
  rw [hEq]
  exact mem_of_mem_nhds (hV i)

def goodBairePrefix {D:ℕ}(f:(ℕ→ℕ)→Paths D)(x:Paths D)(n:ℕ):Set (ℕ→ℕ):=
  {α|x∈closure (f '' baireCyl (fun i:Fin n=>α i.val))}
lemma goodBairePrefix_closed {D:ℕ}(f:(ℕ→ℕ)→Paths D)(x:Paths D)(n:ℕ):
    IsClosed (goodBairePrefix f x n):=by
  apply isOpen_compl_iff.mp
  have H:(goodBairePrefix f x n)ᶜ=
    ⋃α∈(goodBairePrefix f x n)ᶜ,baireCyl (fun i:Fin n=>α i.val):=by
    ext β
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨β,mem_iUnion.mpr ⟨h,fun _=>rfl⟩⟩
    · intro h
      obtain ⟨α,hα⟩:=mem_iUnion.mp h
      obtain ⟨hαBad,hβα⟩:=mem_iUnion.mp hα
      have he:(fun i:Fin n=>β i.val)=(fun i=>α i.val):=funext hβα
      exact fun hg=>hαBad (by change x∈closure (f '' baireCyl (fun i:Fin n=>α i.val));rw [←he];exact hg)
  rw [H]
  exact isOpen_biUnion fun α _=>baireCyl_open _
lemma goodBairePrefix_anti {D:ℕ}(f:(ℕ→ℕ)→Paths D)(x:Paths D):
    Antitone (goodBairePrefix f x):=by
  intro i j hij α hα
  have H:baireCyl (fun k:Fin j=>α k.val)⊆baireCyl (fun k:Fin i=>α k.val):=fun β hβ k=>hβ ⟨k.val,k.isLt.trans_le hij⟩
  exact closure_mono (Set.image_mono H) hα

lemma pruned_closure_subset_range {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hf:Continuous f)(hGood:a<capacity q (range f)):
    (⋂n,closure (f '' BaireDomain (prunedStages hq f hGood n).bound))⊆range f:=by
  intro x hx
  let B:=infiniteBounds hq f hGood
  let P:=boundedBaire B
  have hP:IsCompact P:=boundedBaire_compact B
  let F:ℕ→Set (ℕ→ℕ):=fun n=>P∩goodBairePrefix f x n
  have hFc:∀n,IsCompact (F n):=fun n=>hP.inter_right (goodBairePrefix_closed f x n)
  have hFcl:∀n,IsClosed (F n):=fun n=>(hFc n).isClosed
  have hFanti:Antitone F:=fun i j hij=>inter_subset_inter_right P (goodBairePrefix_anti f x hij)
  have hFnon:∀n,(F n).Nonempty:=by
    intro n
    have hX:=mem_iInter.mp hx n
    have he:(prunedStages hq f hGood n).bound=(fun i:Fin n=>B i.val):=funext (infiniteBounds_agreement hq f hGood n)
    rw [he,baireDomain_as_cylinders,Set.image_iUnion] at hX
    simp_rw [Set.image_iUnion] at hX
    rw [Finset.closure_biUnion] at hX
    obtain ⟨w,hw⟩:=mem_iUnion.mp hX
    obtain ⟨hwFin,hwX⟩:=mem_iUnion.mp hw
    obtain ⟨α,hαP,hαw⟩:=boundedBaire_extend hwFin
    refine ⟨α,hαP,?_⟩
    change x∈closure (f '' baireCyl (fun i:Fin n=>α i.val))
    rw [show (fun i:Fin n=>α i.val)=w from funext hαw]
    exact hwX
  obtain ⟨α,hα⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun n=>hFanti (Nat.le_succ n)) hFnon (hFc 0) hFcl
  refine ⟨α,?_⟩
  by_contra! h
  obtain ⟨U,V,hU,hV,hfα,hxV,hDis⟩:=t2_separation h
  obtain ⟨n,hn⟩:=baireCyl_basis (f⁻¹' U) (hU.preimage hf) hfα
  have hαGood:x∈closure (f '' baireCyl (fun i:Fin n=>α i.val)):=(mem_iInter.mp hα n).2
  have hSub:f '' baireCyl (fun i:Fin n=>α i.val)⊆Vᶜ:=by
    rintro y ⟨β,hβ,rfl⟩ hyV
    exact (Set.disjoint_left.mp hDis (hn hβ)) hyV
  exact (closure_minimal hSub hV.isClosed_compl hαGood) hxV

/-- Actual Choquet capacitability of analytic sets for this genuine
dyadic capacity, proved by progressively finite Baire-coordinate
pruning and a compactness argument on the actual bounded Baire
space, not assumed from an external compact approximation lemma. -/
theorem analytic_capacity_compact {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)
    (E:Set (Paths D))(hE:AnalyticSet E){a:ℝ≥0∞}(ha:a<capacity q E):
    ∃K⊆E,IsCompact K∧a≤capacity q K:=by
  rw [AnalyticSet] at hE
  rcases hE with he|⟨f,hf,hRange⟩
  · rw [he,capacity_empty] at ha
    exact (not_lt_of_ge (zero_le _)) ha |>.elim
  · have hGood:a<capacity q (range f):=hRange.symm ▸ ha
    let P:=prunedStages hq f hGood
    let K:ℕ→Set (Paths D):=fun n=>closure (f '' BaireDomain (P n).bound)
    have hAnti:Antitone K:=fun i j hij=>closure_mono (Set.image_mono (prunedStages_domain_antitone hq f hGood hij))
    have hComp:∀n,IsCompact (K n):=fun n=>isClosed_closure.isCompact
    refine ⟨⋂n,K n,?_ ,isClosed_iInter (fun _=>isClosed_closure) |>.isCompact,?_⟩
    · rw [←hRange]
      exact pruned_closure_subset_range hq f hf hGood
    · rw [capacity_decreasing_compacts q K hAnti hComp]
      exact le_iInf fun n=>(P n).good.le.trans (capacity_mono q subset_closure)
end
end R339.Frostman
