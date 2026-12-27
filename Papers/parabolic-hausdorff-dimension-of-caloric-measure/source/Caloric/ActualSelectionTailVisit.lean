import Caloric.ActualSelectionTailMass

/-! Exact arbitrary-start finite visit enumeration, actual chain weights
and binomial ratio of physical scales. First full-tail and every older
edge pay 65536. No probabilistic independence after entrance asserted. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1200000

def selectionVisits {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(s i:Fin (n+1)):Set (RenewalExperiment n):=
  {v|∃P:List (Fin (n+1)),renewalActualChain (B:=B) a κ C x₀ v (s::(P++[i]))}

def selectionVisitSubsets {n:ℕ}(s i:Fin (n+1)):Finset (Finset (Fin (n+1))):=
  (Finset.Ioo i (s)).powerset

theorem selection_visit_descending {n:ℕ}(s i:Fin (n+1))(hi:i<s)
    (J:Finset (Fin (n+1)))(hJ:J∈selectionVisitSubsets s i):
    (s::(renewalVisitList J++[i])).Pairwise (fun a b=>b<a):=by
  have hSub:J⊆Finset.Ioo i (s):=Finset.mem_powerset.mp hJ
  have hp:(renewalVisitList J).Pairwise (fun a b=>b<a):=
    (Finset.sortedGT_sort J).pairwise
  apply List.pairwise_cons.mpr
  refine ⟨?_,List.pairwise_append.mpr ⟨hp,by simp,?_⟩⟩
  · intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact (Finset.mem_Ioo.mp (hSub ((Finset.mem_sort (· ≥ ·)).mp h))).2
    · have he:j=i:=by simpa using h
      simpa [he] using hi
  · intro j hj k hk
    have he:k=i:=by simpa using hk
    subst k
    exact (Finset.mem_Ioo.mp (hSub ((Finset.mem_sort (· ≥ ·)).mp hj))).1

theorem selection_visit_enumeration {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(s i:Fin (n+1))(v:RenewalExperiment n):
    v∈selectionVisits (B:=B) a κ C x₀ s i↔
      ∃J∈selectionVisitSubsets s i,
        renewalActualChain (B:=B) a κ C x₀ v (s::(renewalVisitList J++[i])):=by
  constructor
  · rintro ⟨P,hP⟩
    let J:=P.toFinset
    have hD:=renewalActualChain_descending a κ C x₀ v _ hP
    have hTail:=(List.pairwise_cons.mp hD).2
    have hPP:=(List.pairwise_append.mp hTail).1
    have hSub:J⊆Finset.Ioo i (s):=by
      intro j hj
      have hj':j∈P:=List.mem_toFinset.mp hj
      exact Finset.mem_Ioo.mpr ⟨(List.pairwise_append.mp hTail).2.2 j hj' i (by simp),
        (List.pairwise_cons.mp hD).1 j (List.mem_append_left _ hj')⟩
    have hn:P.Nodup:=List.nodup_iff_pairwise_ne.mpr (hPP.imp (fun h=>ne_of_gt h))
    have hSort:renewalVisitList J=P:=
      (List.toFinset_sort (r:=(· ≥ ·)) hn).mpr (hPP.imp (fun h=>le_of_lt h))
    refine ⟨J,Finset.mem_powerset.mpr hSub,?_⟩
    rwa [hSort]
  · rintro ⟨J,hJ,h⟩
    exact ⟨renewalVisitList J,h⟩

theorem selectionVisits_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(s i:Fin (n+1)):
    MeasurableSet (selectionVisits (B:=B) a κ C x₀ s i):=by
  have he:selectionVisits (B:=B) a κ C x₀ s i=
      ⋃J∈selectionVisitSubsets s i,
        {v|renewalActualChain (B:=B) a κ C x₀ v (s::(renewalVisitList J++[i]))}:=by
      ext v;rw [selection_visit_enumeration];simp
  rw [he]
  exact MeasurableSet.biUnion (selectionVisitSubsets s i).finite_toSet.countable
    (fun J _=>renewalActualChain_measurable hB ha κ hC x₀ _)

theorem selectionVisit_weight_le_sum {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(s i:Fin (n+1))(f:RenewalIncomingParam n→ℝ≥0∞)
    (v:RenewalExperiment n):
    (selectionVisits (B:=B) a κ C x₀ s i).indicator (fun v=>f (renewalExperimentParam v)) v≤
      ∑J∈selectionVisitSubsets s i,renewalActualChainWeight (B:=B) a κ C x₀ f
          (s::(renewalVisitList J++[i])) v:=by
  by_cases h:v∈selectionVisits (B:=B) a κ C x₀ s i
  · obtain ⟨J,hJ,hChain⟩:=(selection_visit_enumeration a κ C x₀ s i v (B:=B)).mp h
    rw [indicator_of_mem h]
    have hEq:renewalActualChainWeight (B:=B) a κ C x₀ f
          (s::(renewalVisitList J++[i])) v=f (renewalExperimentParam v):=
          indicator_of_mem (show v∈{v|renewalActualChain (B:=B) a κ C x₀ v
            (s::(renewalVisitList J++[i]))} from hChain) _
    rw [←hEq]
    have hNonneg:∀J∈selectionVisitSubsets s i,
      0≤renewalActualChainWeight (B:=B) a κ C x₀ f
        (s::(renewalVisitList J++[i])) v:=fun _ _=>bot_le
    exact Finset.single_le_sum hNonneg hJ
  · rw [indicator_of_notMem h]
    exact bot_le

theorem selectionVisit_power_sum {n:ℕ}(s i:Fin (n+1))(c:ℝ):
    (∑J∈selectionVisitSubsets s i,c^(renewalVisitList J).length)=
      (1+c)^(s.val-i.val-1):=by
  simp only [selectionVisitSubsets,renewalVisitList,Finset.length_sort]
  rw [Finset.sum_powerset_apply_card]
  rw [show (Finset.Ioo i (s)).card=s.val-i.val-1 by simp [Fin.card_Ioo]]
  rw [show (1+c:ℝ)=c+1 by ring,add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  simp [one_pow,nsmul_eq_mul,mul_comm]

theorem selectionActualVisit_L1_bound {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (s:Fin (n+1))(w₀:RenewalPhase)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hOlder:∀w t i,i.val<s.val→ renewalActualOpenAt (t/renewalListScale (2*K) a i.val) (w i)→ f (w,t)=0)
    (i:Fin (n+1))(hi:i<s):
    (∫⁻v,(selectionVisits (B:=2*K) a κ C x₀ s i).indicator
      (fun v=>f (renewalExperimentParam v)) v∂renewalExperimentLaw n)≤
    ENNReal.ofReal ((65537*√(((2*K:ℕ):ℝ)⁻¹))^(s.val-i.val))*
      ∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n:=by
  have hB:0<2*K:=by omega
  let W:=∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n
  let Jset:=selectionVisitSubsets s i
  let g (J:Finset (Fin (n+1))):RenewalExperiment n→ℝ≥0∞:=
    renewalActualChainWeight (B:=2*K) a κ C x₀ f (s::(renewalVisitList J++[i]))
  let R:=√(renewalListScale (2*K) a s.val)
  let S:=√(renewalListScale (2*K) a i.val)
  let c (J:Finset (Fin (n+1))):ℝ:=(65536:ℝ)*65536^(renewalVisitList J).length*R/S
  have hc:∀J,0 ≤ c J:=by intro J;unfold c R S;positivity
  have hg:∀J,Measurable (g J):=fun J=>
    (hf.comp (renewalExperimentParam_measurable n)).indicator
      (renewalActualChain_measurable hB ha κ hC.isClosed x₀ _)
  have hSum:(∫⁻v,∑J∈Jset,g J v∂renewalExperimentLaw n)=
      ∑J∈Jset,∫⁻v,g J v∂renewalExperimentLaw n:=by
    rw [lintegral_finsetSum' _ (fun J _=>(hg J).aemeasurable)]
  have hBound:∀J∈Jset,(∫⁻v,g J v∂renewalExperimentLaw n)≤ENNReal.ofReal (c J)*W:=by
    intro J hJ
    have H := selectionActualChainMass_bound hK ha κ hκ hC hCn hx₀ s w₀
      f hf hfPast hOlder (renewalVisitList J) i (selection_visit_descending s i hi J hJ)
    simpa [renewalActualChainMass,g,c,R,S,W,pow_succ,mul_comm (65536:ℝ)] using H
  have hReal:(∑J∈Jset,c J)=(65536*R/S)*(65537:ℝ)^(s.val-i.val-1):=by
    unfold c Jset
    have hSum:=selectionVisit_power_sum s i (65536:ℝ)
    rw [show (fun J:Finset (Fin (n+1))=>(65536:ℝ)*65536^(renewalVisitList J).length*R/S)=
      (fun J=>(65536*R/S)*(65536:ℝ)^(renewalVisitList J).length) from funext (fun J=>by ring)]
    rw [←Finset.mul_sum,hSum,show (1+65536:ℝ)=65537 by norm_num]
  have hRatio:R/S=(√(((2*K:ℕ):ℝ)⁻¹))^(s.val-i.val):=
    renewalVisit_PhysicalRatio hB ha hi.le
  let ρ:=√(((2*K:ℕ):ℝ)⁻¹)
  have hCoeff : (∑J∈Jset,c J) ≤ (65537*ρ)^(s.val-i.val) := by
    rw [hReal,show 65536*R/S=65536*(R/S) by ring,hRatio]
    have he : s.val-i.val=(s.val-i.val-1)+1 := by omega
    rw [mul_pow]
    rw [show (65537:ℝ)^(s.val-i.val)=65537^(s.val-i.val-1)*65537 from by
      nth_rw 1 [he];rw [pow_succ]]
    nlinarith [mul_nonneg (show 0≤ρ^(s.val-i.val) by positivity)
      (show 0≤(65537:ℝ)^(s.val-i.val-1) by positivity)]
  calc
    _ ≤ ∫⁻v,∑J∈Jset,g J v∂renewalExperimentLaw n :=
      lintegral_mono (selectionVisit_weight_le_sum a κ C x₀ s i f)
    _ = ∑J∈Jset,∫⁻v,g J v∂renewalExperimentLaw n := hSum
    _ ≤ ∑J∈Jset,ENNReal.ofReal (c J)*W := Finset.sum_le_sum hBound
    _ = (∑J∈Jset,ENNReal.ofReal (c J))*W := by rw [Finset.sum_mul]
    _ ≤ _ := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun J _=>hc J)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCoeff) W

theorem selectionPrefixMassSum_bound {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (s:Fin (n+1))(w₀:RenewalPhase)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hOlder:∀w t i,i.val<s.val→ renewalActualOpenAt (t/renewalListScale (2*K) a i.val) (w i)→ f (w,t)=0)
    (i:Fin (n+1))(hi:i<s):
    (∑ J ∈ selectionVisitSubsets s i,
      renewalActualChainMass (B:=2*K) a κ C x₀ f (s::(renewalVisitList J++[i])))≤
    ENNReal.ofReal ((65537*√(((2*K:ℕ):ℝ)⁻¹))^(s.val-i.val))*
      ∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n:=by
  have hB:0<2*K:=by omega
  let W:=∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n
  let Jset:=selectionVisitSubsets s i
  let g (J:Finset (Fin (n+1))):RenewalExperiment n→ℝ≥0∞:=
    renewalActualChainWeight (B:=2*K) a κ C x₀ f (s::(renewalVisitList J++[i]))
  let R:=√(renewalListScale (2*K) a s.val)
  let S:=√(renewalListScale (2*K) a i.val)
  let c (J:Finset (Fin (n+1))):ℝ:=(65536:ℝ)*65536^(renewalVisitList J).length*R/S
  have hc:∀J,0 ≤ c J:=by intro J;unfold c R S;positivity
  have hg:∀J,Measurable (g J):=fun J=>
    (hf.comp (renewalExperimentParam_measurable n)).indicator
      (renewalActualChain_measurable hB ha κ hC.isClosed x₀ _)
  have hSum:(∫⁻v,∑J∈Jset,g J v∂renewalExperimentLaw n)=
      ∑J∈Jset,∫⁻v,g J v∂renewalExperimentLaw n:=by
    rw [lintegral_finsetSum' _ (fun J _=>(hg J).aemeasurable)]
  have hBound:∀J∈Jset,(∫⁻v,g J v∂renewalExperimentLaw n)≤ENNReal.ofReal (c J)*W:=by
    intro J hJ
    have H := selectionActualChainMass_bound hK ha κ hκ hC hCn hx₀ s w₀
      f hf hfPast hOlder (renewalVisitList J) i (selection_visit_descending s i hi J hJ)
    simpa [renewalActualChainMass,g,c,R,S,W,pow_succ,mul_comm (65536:ℝ)] using H
  have hReal:(∑J∈Jset,c J)=(65536*R/S)*(65537:ℝ)^(s.val-i.val-1):=by
    unfold c Jset
    have hSum:=selectionVisit_power_sum s i (65536:ℝ)
    rw [show (fun J:Finset (Fin (n+1))=>(65536:ℝ)*65536^(renewalVisitList J).length*R/S)=
      (fun J=>(65536*R/S)*(65536:ℝ)^(renewalVisitList J).length) from funext (fun J=>by ring)]
    rw [←Finset.mul_sum,hSum,show (1+65536:ℝ)=65537 by norm_num]
  have hRatio:R/S=(√(((2*K:ℕ):ℝ)⁻¹))^(s.val-i.val):=
    renewalVisit_PhysicalRatio hB ha hi.le
  let ρ:=√(((2*K:ℕ):ℝ)⁻¹)
  have hCoeff : (∑J∈Jset,c J) ≤ (65537*ρ)^(s.val-i.val) := by
    rw [hReal,show 65536*R/S=65536*(R/S) by ring,hRatio]
    have he : s.val-i.val=(s.val-i.val-1)+1 := by omega
    rw [mul_pow]
    rw [show (65537:ℝ)^(s.val-i.val)=65537^(s.val-i.val-1)*65537 from by
      nth_rw 1 [he];rw [pow_succ]]
    nlinarith [mul_nonneg (show 0≤ρ^(s.val-i.val) by positivity)
      (show 0≤(65537:ℝ)^(s.val-i.val-1) by positivity)]
  change (∑ J ∈ Jset, ∫⁻v,g J v∂renewalExperimentLaw n) ≤ _
  calc
    _ ≤ ∑J∈Jset,ENNReal.ofReal (c J)*W := Finset.sum_le_sum hBound
    _ = (∑J∈Jset,ENNReal.ofReal (c J))*W := by rw [Finset.sum_mul]
    _ ≤ _ := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun J _=>hc J)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCoeff) W


end Caloric.Actual
