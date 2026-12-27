import Caloric.ActualSelectionRunPayment

/-! Deterministic finite descending trace and charge aggregation.
The relation instantiated below is the actual smallest older OPEN
choice on the same nested-list Wiener path. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1300000

/-- The last index of an explicitly nonempty prefix. -/
def selectionLast {n:ℕ}(s:Fin (n+1))(Q:List (Fin (n+1))):Fin (n+1):=
  (s::Q).getLast? |>.getD s

lemma selectionLast_append {n:ℕ}(s i:Fin (n+1))(Q:List (Fin (n+1))):
    selectionLast s (Q++[i])=i:=by
  unfold selectionLast
  rw [←List.cons_append,List.getLast?_concat]
  rfl

lemma selectionLast_mem {n:ℕ}(s:Fin (n+1))(Q:List (Fin (n+1))):
    selectionLast s Q ∈ s::Q:=by
  cases h:(s::Q).getLast? with
  | none=>simp at h
  | some x=>simpa only [selectionLast,h,Option.getD_some] using List.mem_of_getLast? h

/-- A strictly decreasing relation can always be followed to a
terminal vertex. No probability or Markov assumption enters here. -/
theorem selection_trace_exists {n:ℕ}(R:Fin (n+1)→Fin (n+1)→Prop)
    (hDec:∀m i,R m i→i<m)(s:Fin (n+1)):
    ∃P:List (Fin (n+1)), (s::P).IsChain R ∧ ∀i,¬R (selectionLast s P) i := by
  classical
  have aux : ∀q:ℕ,∀s:Fin (n+1),s.val=q→
      ∃P:List (Fin (n+1)), (s::P).IsChain R ∧ ∀i,¬R (selectionLast s P) i := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih=>
      intro s hs
      by_cases hNext:∃i,R s i
      · obtain ⟨i,hi⟩:=hNext
        obtain ⟨P,hP,hTerm⟩:=ih i.val (by rw [←hs];exact hDec s i hi) i rfl
        refine ⟨i::P,List.isChain_cons_cons.mpr ⟨hi,hP⟩,?_⟩
        have hLast:selectionLast s (i::P)=selectionLast i P:=by
          unfold selectionLast
          cases P with
          | nil=>simp
          | cons a Q=>
            simp only [List.getLast?_cons_cons]
            cases hL:(a::Q).getLast? with
            | none=>simp at hL
            | some x=>rfl
        rw [hLast]
        exact hTerm
      · exact ⟨[],by simp,by simpa [selectionLast] using not_exists.mp hNext⟩
  exact aux s.val s rfl

/-- The possible prefix ending at i is indexed by its exact set J of
intermediate indices. Its cost is zero off the true chain event. -/
def selectionPrefixCharge {n:ℕ}(R:Fin (n+1)→Fin (n+1)→Prop)
    (U:Fin (n+1)→ℝ)(H:ℝ)(s i:Fin (n+1))(J:Finset (Fin (n+1))):ℝ≥0∞:=
  if (s::(renewalVisitList J++[i])).IsChain R then
    renewalHazardWeight ((U i-U (selectionLast s (renewalVisitList J)))/H^2) else 0

/-- Telescope along the actual finite descending chain, injecting each
prefix charge into the finite sum over its older end index and exact
intermediate subset. The theorem is generic only in its deterministic
relation; the actual instantiation derives that relation and terminal
contact from the true finite-list stopped process. -/
theorem selection_trace_charge {n:ℕ}(R:Fin (n+1)→Fin (n+1)→Prop)
    (hDec:∀m i,R m i→i<m)(U:Fin (n+1)→ℝ)(hU:∀i,0≤U i)
    (hMono:∀m i,i≤m→U m≤U i){H:ℝ}(hH:0<H)(s:Fin (n+1)) :
    ∀P Q:List (Fin (n+1)), (s::(Q++P)).IsChain R→
    renewalHazardWeight (U (selectionLast s (Q++P))/H^2)≤
      renewalHazardWeight (U (selectionLast s Q)/H^2)+
      ∑i ∈ P.toFinset,∑J ∈ selectionVisitSubsets s i,selectionPrefixCharge R U H s i J := by
  intro P
  induction P with
  | nil=>intro Q h; simp
  | cons i P ih=>
    intro Q h
    have hPair:(s::(Q++i::P)).Pairwise (fun m i=>i<m):=
      List.isChain_iff_pairwise.mp (h.imp hDec)
    have hQPair:Q.Pairwise (fun m i=>i<m):=
      (List.pairwise_append.mp (List.pairwise_cons.mp hPair).2).1
    have hi:i<s:=(List.pairwise_cons.mp hPair).1 i (by simp)
    have hiP:i∉P:=by
      intro hiP
      exact (lt_irrefl i) ((List.pairwise_cons.mp (List.pairwise_append.mp
        (List.pairwise_cons.mp hPair).2).2.1).1 i hiP)
    let J:=Q.toFinset
    have hSub:J⊆Finset.Ioo i s:=by
      intro b hb
      have hbQ:b∈Q:=List.mem_toFinset.mp hb
      exact Finset.mem_Ioo.mpr ⟨(List.pairwise_append.mp (List.pairwise_cons.mp hPair).2).2.2 b hbQ i (by simp),
        (List.pairwise_cons.mp hPair).1 b (List.mem_append_left _ hbQ)⟩
    have hJ:J∈selectionVisitSubsets s i:=Finset.mem_powerset.mpr hSub
    have hNodup:Q.Nodup:=List.nodup_iff_pairwise_ne.mpr (hQPair.imp (fun h=>ne_of_gt h))
    have hSort:renewalVisitList J=Q:=
      (List.toFinset_sort (r:=(· ≥ ·)) hNodup).mpr (hQPair.imp (fun h=>le_of_lt h))
    have hPrefix:(s::(Q++[i])).IsChain R:=by
      have he:(s::(Q++[i]))++P=s::(Q++i::P):=by simp [List.append_assoc]
      exact (List.isChain_append.mp (he.symm▸h)).1
    have hPrevMem:selectionLast s Q∈s::Q:=selectionLast_mem _ _
    have hPrev:i≤selectionLast s Q:=by
      rcases List.mem_cons.mp hPrevMem with hs|hq
      · exact le_of_lt (by simpa [hs] using hi)
      · exact le_of_lt (Finset.mem_Ioo.mp (hSub (List.mem_toFinset.mpr hq))).1
    have hc:selectionPrefixCharge R U H s i J=
        renewalHazardWeight ((U i-U (selectionLast s Q))/H^2):=by
      unfold selectionPrefixCharge
      rw [hSort,if_pos hPrefix]
    have hCharge:renewalHazardWeight ((U i-U (selectionLast s Q))/H^2)≤
        ∑J∈selectionVisitSubsets s i,selectionPrefixCharge R U H s i J:=by
      rw [←hc]
      exact Finset.single_le_sum (fun _ _=>bot_le) hJ
    have hStep:renewalHazardWeight (U i/H^2)≤
        renewalHazardWeight (U (selectionLast s Q)/H^2)+
        renewalHazardWeight ((U i-U (selectionLast s Q))/H^2):=by
      rw [show U i/H^2=U (selectionLast s Q)/H^2+(U i-U (selectionLast s Q))/H^2 by ring]
      exact selectionHazard_add_le (div_nonneg (hU _) (sq_nonneg _)) (div_nonneg (sub_nonneg.mpr (hMono _ _ hPrev)) (sq_nonneg _))
    have he:(Q++[i])++P=Q++i::P:=by simp [List.append_assoc]
    have hRest:=ih (Q++[i]) (by rw [he];exact h)
    rw [he,selectionLast_append] at hRest
    refine hRest.trans ?_
    rw [List.toFinset_cons,Finset.sum_insert ((fun h=>hiP (List.mem_toFinset.mp h)))]
    have hStep':renewalHazardWeight (U i/H^2)≤
        renewalHazardWeight (U (selectionLast s Q)/H^2)+
        ∑J∈selectionVisitSubsets s i,selectionPrefixCharge R U H s i J:=
      hStep.trans (add_le_add_right hCharge _)
    have hAdd:=add_le_add_left hStep'
      (∑a∈P.toFinset,∑J∈selectionVisitSubsets s a,selectionPrefixCharge R U H s a J)
    exact hAdd.trans_eq (by ac_rfl)

/-- Actual pointwise full-list elapsed defect is dominated by all
actual reached correction-prefix charges. This follows from the true
terminal contact identity and descent, not any assumed probability. -/
theorem selection_actual_pointwise_charge {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ){C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)
    (s:Fin (n+1))(v:RenewalExperiment n)
    (hFin:∀i:Fin (n+1),renewalExperimentElapsed B a κ C x₀ i.val v≠⊤)
    {H:ℝ}(hH:0<H):
    let U:Fin (n+1)→ℝ:=fun i=>(renewalExperimentElapsed B a κ C x₀ i.val v).toReal
    let R:=renewalActualStep (B:=B) a κ C x₀ v
    renewalHazardWeight (U 0/H^2)≤renewalHazardWeight (U s/H^2)+
      ∑i∈Finset.Iio s,∑J∈selectionVisitSubsets s i,selectionPrefixCharge R U H s i J:=by
  intro U R
  have hDec:∀m i,R m i→i<m:=fun m i h=>renewalActualStep_decreases a κ C x₀ v h
  have hMono:∀m i,i≤m→U m≤U i:=fun m i h=>
    ENNReal.toReal_mono (hFin i) (renewalExperimentElapsed_nested hB ha κ hC x₀ h v)
  obtain ⟨P,hChain,hTerminal⟩:=selection_trace_exists R hDec s
  have hEq:U 0=U (selectionLast s P):=congrArg ENNReal.toReal
    (selection_terminal_elapsed_eq hB ha κ hC x₀ v (selectionLast s P) (hFin _) hTerminal)
  have hTrace:=selection_trace_charge R hDec U (fun _=>ENNReal.toReal_nonneg) hMono hH s P [] (by simpa using hChain)
  simp only [List.nil_append,selectionLast,List.getLast?_singleton,Option.getD_some] at hTrace
  rw [hEq]
  refine hTrace.trans (add_le_add_right ?_ _)
  have hp:(s::P).Pairwise (fun m i=>i<m):=List.isChain_iff_pairwise.mp (hChain.imp hDec)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_Iio.mpr ((List.pairwise_cons.mp hp).1 i (List.mem_toFinset.mp hi))
  · intro i _ _;exact bot_le

end Caloric.Actual
