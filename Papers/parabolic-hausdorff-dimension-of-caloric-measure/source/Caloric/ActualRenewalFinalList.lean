import Caloric.ActualRenewalVisitBound

/-! The actual physical correction procedure terminates at a
unique final oldest index: decreasing chosen indices are forced
by smallest-open selection. Its output record agrees literally
with the full original list's first admissible contact, on the
same continuous trajectory, hence the terminal subkernel is a
submeasure of the fixed-list and full-list time/location law.
Combined with actual visit L1, this gives the second assertion of
source Lemma9. All source-only until kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000

/-- Terminal chain existence by actual finite-index well-founded
induction. A deterministic discrete path is used only to describe
the index sequence of the SAME continuous trajectory. -/
theorem renewal_terminal_chain_exists {n:ℕ}(R:Fin (n+1)→ Fin (n+1)→ Prop)
    (hDec:∀m i,R m i→ i<m)(m:Fin (n+1)):
    ∃L:List (Fin (n+1)),∃i:Fin (n+1),
      (m::L).IsChain R∧(m::L).getLast?=some i∧¬∃j,R i j:=by
  induction m using (measure (fun i:Fin (n+1)=>i.val)).wf.induction with
  | h m ih=>
    by_cases hs:∃j,R m j
    · obtain ⟨j,hj⟩:=hs
      obtain ⟨L,i,hL,hLast,hTerminal⟩:=ih j (show j.val<m.val from hDec m j hj)
      exact ⟨j::L,i,List.isChain_cons_cons.mpr ⟨hj,hL⟩,by simpa using hLast,hTerminal⟩
    · exact ⟨[],m,by simp,by simp,hs⟩

/-- Unique terminal chain for a single-valued relation (no
probabilistic independence premise). -/
theorem renewal_terminal_chain_unique {α:Type*}(R:α→α→ Prop)
    (hUnique:∀m i j,R m i→ R m j→ i=j):
    ∀L L':List α,∀m i j:α,
      (m::L).IsChain R→(m::L').IsChain R→
      (m::L).getLast?=some i→(m::L').getLast?=some j→
      (¬∃q,R i q)→(¬∃q,R j q)→ L=L'∧i=j:=by
  intro L
  induction L with
  | nil=>
    intro L' m i j h h' hi hj hiT hjT
    have him:i=m:=by simpa using hi.symm
    subst i
    cases L' with
    | nil=>exact ⟨rfl,by simpa using hj⟩
    | cons y ys=>exact (hiT ⟨y,(List.isChain_cons_cons.mp h').1⟩).elim
  | cons y ys ih=>
    intro L' m i j h h' hi hj hiT hjT
    cases L' with
    | nil=>
      have hjm:j=m:=by simpa using hj.symm
      subst j
      exact (hjT ⟨y,(List.isChain_cons_cons.mp h).1⟩).elim
    | cons z zs=>
      have h1:=List.isChain_cons_cons.mp h
      have h2:=List.isChain_cons_cons.mp h'
      have hEq:y=z:=hUnique m y z h1.1 h2.1
      subst z
      have hTail:=ih zs y i j h1.2 h2.2 (by simpa using hi)
        (by simpa using hj) hiT hjT
      exact ⟨by rw [hTail.1],hTail.2⟩

theorem renewalActualTerminal_iff_closed {n B:ℕ}(a:ℝ≥0)
    (κ:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)
    (v:RenewalExperiment n)(m:Fin (n+1)):
    (¬∃j,renewalActualStep (B:=B) a κ C x₀ v m j)↔
      ∀j:Fin (n+1),j<m→¬renewalActualOpenAt
        ((v.2.1+(renewalExperimentElapsed B a κ C x₀ m.val v).toReal)/
          renewalListScale B a j.val) (v.1 j):=by
  let t:=v.2.1+(renewalExperimentElapsed B a κ C x₀ m.val v).toReal
  let A:Finset (Fin (n+1)):=Finset.univ.filter (fun i=>i<m∧
    renewalActualOpenAt (t/renewalListScale B a i.val) (v.1 i))
  constructor
  · intro h j hj hOpen
    have hN:A.Nonempty:=⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hOpen⟩⟩
    let i:=A.min' hN
    have hI: i∈A:=Finset.min'_mem _ _
    have hE:renewalActualStep (B:=B) a κ C x₀ v m i:=by
      refine ⟨(Finset.mem_filter.mp hI).2.1,(Finset.mem_filter.mp hI).2.2,?_⟩
      intro j' hj' hOpen'
      have hMem:j'∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hj'.trans (Finset.mem_filter.mp hI).2.1,hOpen'⟩
      exact (not_le_of_gt hj') (Finset.min'_le _ _ hMem)
    exact h ⟨i,hE⟩
  · intro h hE
    obtain ⟨j,hj⟩:=hE
    exact h j hj.1 hj.2.1

def renewalFinalList {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(i:Fin (n+1)):Set (RenewalExperiment n):=
  {v|(∃L:List (Fin (n+1)),renewalActualChain (B:=B) a κ C x₀ v (Fin.last n::L)∧
      (Fin.last n::L).getLast?=some i)∧
      (¬∃j,renewalActualStep (B:=B) a κ C x₀ v i j)}

/-- True final path partition, without a condition about finite
times; the actual physical output record uses the finite carrier
proved separately. -/
theorem renewalFinalList_partition {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(v:RenewalExperiment n):
    ∃!i:Fin (n+1),v∈renewalFinalList (B:=B) a κ C x₀ i:=by
  let R:=renewalActualStep (B:=B) a κ C x₀ v
  obtain ⟨L,i,hL,hLast,hT⟩:=renewal_terminal_chain_exists R
    (fun _ _=>renewalActualStep_decreases a κ C x₀ v) (Fin.last n)
  refine ⟨i,⟨⟨L,hL,hLast⟩,hT⟩,?_⟩
  intro j hj
  obtain ⟨⟨L',hL',hLast'⟩,hT'⟩:=hj
  exact (renewal_terminal_chain_unique R (fun _ _ _=>renewalActualStep_unique a κ C x₀ v)
    L L' (Fin.last n) i j hL hL' hLast hLast' hT hT').2.symm

theorem renewalFinalList_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1)):
    MeasurableSet (renewalFinalList (B:=B) a κ C x₀ i):=by
  have hReach:MeasurableSet {v:RenewalExperiment n|∃L:List (Fin (n+1)),
      renewalActualChain (B:=B) a κ C x₀ v (Fin.last n::L)∧
      (Fin.last n::L).getLast?=some i}:=by
    have he:{v:RenewalExperiment n|∃L:List (Fin (n+1)),
      renewalActualChain (B:=B) a κ C x₀ v (Fin.last n::L)∧(Fin.last n::L).getLast?=some i}=
      ⋃L:List (Fin (n+1)),({v|renewalActualChain (B:=B) a κ C x₀ v (Fin.last n::L)}∩
        {v|(Fin.last n::L).getLast?=some i}):=by ext v;simp
    rw [he]
    exact MeasurableSet.iUnion fun L=>(renewalActualChain_measurable hB ha κ hC x₀ _).inter
      (MeasurableSet.const _)
  have hEnd:MeasurableSet {v:RenewalExperiment n|¬∃j,renewalActualStep (B:=B) a κ C x₀ v i j}:=by
    have he:{v:RenewalExperiment n|¬∃j,renewalActualStep (B:=B) a κ C x₀ v i j}=
      (⋃j:Fin (n+1),{v|renewalActualChain (B:=B) a κ C x₀ v [i,j]})ᶜ:=by
      ext v;simp [renewalActualChain,List.isChain_cons_cons]
    rw [he]
    exact (MeasurableSet.iUnion fun j=>renewalActualChain_measurable hB ha κ hC x₀ _).compl
  exact hReach.inter hEnd

theorem renewalFinalList_subset_visit {n B:ℕ}(a:ℝ≥0)
    (κ:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)
    (i:Fin (n+1))(hi:i<Fin.last n):
    renewalFinalList (B:=B) a κ C x₀ i⊆renewalVisits (B:=B) a κ C x₀ i:=by
  intro v hv
  obtain ⟨⟨L,hL,hLast⟩,hT⟩:=hv
  cases L with
  | nil=>have he:Fin.last n=i:=by simpa using hLast
         exact (lt_irrefl i (he▸hi)).elim
  | cons j Q=>
    have hN:j::Q≠[]:=by simp
    have he:(j::Q).getLast?=some i:=by simpa using hLast
    have hSplit:List.dropLast (j::Q)++[i]=j::Q:=
      List.dropLast_append_getLast? (a:=i) (by simp [he])
    refine ⟨List.dropLast (j::Q),?_⟩
    rwa [hSplit]

def renewalExperimentRecord {n:ℕ}(B:ℕ)(a:ℝ≥0)
    (κ:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)(m:ℕ)
    (v:RenewalExperiment n):RenewalFamily (n+1)×RenewalReleaseState:=
  (v.1,(v.2.1+(renewalExperimentElapsed B a κ C x₀ m v).toReal,
    physicalPos (renewalIncomingPoint κ C x₀ v)
      (renewalExperimentElapsed B a κ C x₀ m v).toNNReal v.2.2.2))

theorem renewalExperimentRecord_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(m:ℕ):
    Measurable (renewalExperimentRecord B a κ C x₀ m):=by
  let u:=renewalExperimentElapsed B a κ C x₀ m
  have hu:=renewalExperimentElapsed_measurable hB ha κ hC x₀ m
  have hx:=renewalIncomingPoint_measurable κ hC.measurableSet x₀
  have hp:Measurable (fun v:RenewalExperiment n=>v.2.2.2 (u v).toNNReal):=
    continuous_eval.measurable.comp (measurable_snd.snd.snd.prodMk (ENNReal.measurable_toNNReal.comp hu))
  unfold renewalExperimentRecord physicalPos
  exact measurable_fst.prodMk ((measurable_snd.fst.add (ENNReal.measurable_toReal.comp hu)).prodMk
    (hx.add (hp.const_smul (√(2:ℝ)))))

/-- At genuine final list i, its true accepted contact is exactly
the full list's contact, including time and spatial location. -/
theorem renewalFinalList_record_eq {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ){C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)
    (i:Fin (n+1))(v:RenewalExperiment n)
    (hv:v∈renewalFinalList (B:=B) a κ C x₀ i)
    (hFin:renewalExperimentElapsed B a κ C x₀ i.val v≠⊤):
    renewalExperimentRecord B a κ C x₀ 0 v=renewalExperimentRecord B a κ C x₀ i.val v:=by
  let s:SpaceTime 1:=(renewalIncomingPoint κ C x₀ v,timeMake v.2.1)
  let p:=v.2.2.2
  let U:=renewalExperimentElapsed B a κ C x₀ i.val v
  let z:=trajectory .forward s p U.toNNReal
  have hZ:z∉renewalTailDomain B a v.1 C i.val:=
    (exitTime_isLeast (renewalTailDomain_open B a v.1 hC i.val) hFin).1
  have hClo:∀j:Fin (n+1),j < i →¬renewalActualOpenAt
    ((v.2.1+U.toReal)/renewalListScale B a j.val) (v.1 j):=
    (renewalActualTerminal_iff_closed a κ C x₀ v i (B:=B)).mp hv.2
  have hz: z∉renewalTailDomain B a v.1 C 0:=by
    have H:=(renewalTailDomain_notMem_iff hB ha v.1 C i.val z).mp hZ
    refine (renewalTailDomain_notMem_iff hB ha v.1 C 0 z).mpr ⟨H.1,?_⟩
    intro j _
    by_cases h:j < i
    · change ¬renewalActualOpenAt ((v.2.1+U.toReal)/renewalListScale B a j.val) (v.1 j)
      exact hClo j h
    · exact H.2 j (le_of_not_gt h)
  have hT₀:renewalExperimentElapsed B a κ C x₀ 0 v≤(U.toNNReal:ℝ≥0∞):=
    (exitTime_le_iff_hit (renewalTailDomain_open B a v.1 hC 0) s p U.toNNReal).mpr
      ⟨U.toNNReal,le_rfl,hz⟩
  rw [ENNReal.coe_toNNReal hFin] at hT₀
  have he:renewalExperimentElapsed B a κ C x₀ 0 v=U:=
    le_antisymm hT₀ (renewalExperimentElapsed_nested hB ha κ hC x₀ (Nat.zero_le i.val) v)
  unfold renewalExperimentRecord
  rw [he]

/-- Weighted actual finite incoming physical experiment. -/
def renewalWeightedExperiment {n:ℕ}(f:RenewalIncomingParam n→ℝ≥0∞):
    Measure (RenewalExperiment n):=
  (renewalExperimentLaw n).withDensity (fun v=>f (renewalExperimentParam v))

def renewalFinalListFinite {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(i:Fin (n+1)):Set (RenewalExperiment n):=
  renewalFinalList (B:=B) a κ C x₀ i ∩{v|renewalExperimentElapsed B a κ C x₀ i.val v≠⊤}

theorem renewalFinalListFinite_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1)):
    MeasurableSet (renewalFinalListFinite (B:=B) a κ C x₀ i):=
  (renewalFinalList_measurable hB ha κ hC x₀ i).inter
    (measurableSet_eq_fun (renewalExperimentElapsed_measurable hB ha κ hC x₀ i.val) measurable_const).compl

def renewalActualFinalSubmeasure {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(i:Fin (n+1))(f:RenewalIncomingParam n→ℝ≥0∞):
    Measure (RenewalFamily (n+1)×RenewalReleaseState):=
  Measure.map (renewalExperimentRecord B a κ C x₀ 0)
    ((renewalWeightedExperiment f).restrict (renewalFinalListFinite (B:=B) a κ C x₀ i))

/-- Actual output subkernel is the restriction of fixed longer
list hit, not a proxy. The pushforward has the full same output
phase-time-location data, so arbitrary actual test/density bounds
transfer by measure comparison. -/
theorem renewalActualFinalSubmeasure_le_tail {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1))(f:RenewalIncomingParam n→ℝ≥0∞):
    renewalActualFinalSubmeasure (B:=B) a κ C x₀ i f≤
      Measure.map (renewalExperimentRecord B a κ C x₀ i.val) (renewalWeightedExperiment f):=by
  unfold renewalActualFinalSubmeasure
  let ν:=renewalWeightedExperiment f
  let A:=renewalFinalListFinite (B:=B) a κ C x₀ i
  let F:=renewalExperimentRecord B a κ C x₀ 0
  let G:=renewalExperimentRecord B a κ C x₀ i.val
  have hA:=renewalFinalListFinite_measurable hB ha κ hC x₀ i
  have hG:=renewalExperimentRecord_measurable hB ha κ hC x₀ i.val
  have hEq:F=ᵐ[ν.restrict A]G:=
    (ae_restrict_mem hA).mono (fun v hv=>renewalFinalList_record_eq hB ha κ hC x₀ i v hv.1 hv.2)
  change Measure.map F (ν.restrict A)≤Measure.map G ν
  rw [Measure.map_congr hEq]
  exact Measure.map_mono Measure.restrict_le_self hG


/-- Exact original full finite-list output is the sum of the
actual disjoint final-choice submeasures. True finite tails hold
simultaneously a.e. and remain full for any incoming density. -/
theorem renewalActualFinalSubmeasure_sum {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    (f:RenewalIncomingParam n→ℝ≥0∞):
    Measure.sum (fun i:Fin (n+1)=>renewalActualFinalSubmeasure (B:=2*K) a κ C x₀ i f)=
      Measure.map (renewalExperimentRecord (2*K) a κ C x₀ 0) (renewalWeightedExperiment f):=by
  let ν:=renewalWeightedExperiment f
  let F:=renewalExperimentRecord (2*K) a κ C x₀ 0
  let A:Fin (n+1)→ Set (RenewalExperiment n):=
    fun i=>renewalFinalListFinite (B:=2*K) a κ C x₀ i
  have hB:0<2*K:=by omega
  have hF:=renewalExperimentRecord_measurable hB ha κ hC.isClosed x₀ 0
  have hA:∀i,MeasurableSet (A i):=fun i=>renewalFinalListFinite_measurable hB ha κ hC.isClosed x₀ i
  have hDis:Pairwise (Disjoint on A):=by
    intro i j hij
    rw [Function.onFun,Set.disjoint_left]
    intro v hi hj
    have H:=renewalFinalList_partition a κ C x₀ v (B:=2*K)
    obtain ⟨k,hk,hUni⟩:=H
    exact hij ((hUni i hi.1).trans (hUni j hj.1).symm)
  have hAll:∀ᵐv∂ν,v∈⋃i,A i:=by
    have hAC:ν≪renewalExperimentLaw n:=
      withDensity_absolutelyContinuous _ _
    have hFin:∀ᵐv∂ν,v∈renewalExperimentAllFinite (B:=2*K) a κ C x₀:=
      hAC.ae_le (renewalExperimentAllFinite_ae hK ha κ hC hCn x₀)
    filter_upwards [hFin] with v hv
    obtain ⟨i,hi,hu⟩:=renewalFinalList_partition a κ C x₀ v (B:=2*K)
    exact Set.mem_iUnion.mpr ⟨i,hi,hv i⟩
  ext E hE
  let V:=F ⁻¹' E
  have hV:MeasurableSet V:=hF hE
  rw [Measure.sum_apply _ hE,Measure.map_apply hF hE]
  have he:∀i,renewalActualFinalSubmeasure (B:=2*K) a κ C x₀ i f E=ν (V∩A i):=by
    intro i
    unfold renewalActualFinalSubmeasure
    rw [Measure.map_apply hF hE,Measure.restrict_apply hV]
  simp_rw [he]
  have hVD:Pairwise (Disjoint on (fun i=>V∩A i)):=by
    intro i j hij
    exact (hDis hij).mono inter_subset_right inter_subset_right
  rw [←measure_iUnion hVD (fun i=>hV.inter (hA i))]
  apply measure_congr
  filter_upwards [hAll] with v hv
  constructor
  · intro h
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp h
    exact hi.1
  · intro h
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨i,h,hi⟩

/-- The same numerical actual visit bound holds for the true
final-list output submeasure, which by the previous theorem
pushes the same true contact on each path. -/
theorem renewalActualFinalSubmeasure_L1_bound {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    (hκInd:renewalNewestIndependent (fun v=>κ v))
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (w₀:RenewalPhase)(f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hfInd:renewalNewestIndependent f)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale (2*K) a i.val) (w i)→ f (w,t)=0)
    (i:Fin (n+1))(hi:i<Fin.last n):
    renewalActualFinalSubmeasure (B:=2*K) a κ C x₀ i f univ≤
      ENNReal.ofReal ((3/(27*65537):ℝ)*(65537*√(((2*K:ℕ):ℝ)⁻¹))^(n-i.val))*
      ∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n:=by
  have hB:0<2*K:=by omega
  have hR:=renewalExperimentRecord_measurable hB ha κ hC.isClosed x₀ 0
  have hMap:renewalActualFinalSubmeasure (B:=2*K) a κ C x₀ i f univ=
      renewalWeightedExperiment f (renewalFinalListFinite (B:=2*K) a κ C x₀ i):=by
    unfold renewalActualFinalSubmeasure
    rw [Measure.map_apply hR MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  rw [hMap]
  have hSub:renewalFinalListFinite (B:=2*K) a κ C x₀ i⊆renewalVisits (B:=2*K) a κ C x₀ i:=
    inter_subset_left.trans (renewalFinalList_subset_visit a κ C x₀ i hi)
  refine (measure_mono hSub).trans ?_
  unfold renewalWeightedExperiment
  rw [withDensity_apply _ (renewalVisits_measurable hB ha κ hC.isClosed x₀ i),
    ←lintegral_indicator (renewalVisits_measurable hB ha κ hC.isClosed x₀ i)]
  exact renewalActualVisit_L1_bound hK ha κ hκ hκInd hC hCn hx₀ w₀
    f hf hfPast hfInd hOlder i hi

end Caloric.Actual
