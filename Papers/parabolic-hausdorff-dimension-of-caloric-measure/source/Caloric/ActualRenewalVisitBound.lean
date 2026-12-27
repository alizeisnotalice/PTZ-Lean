import Caloric.ActualRenewalChainMass
import Mathlib.Order.Interval.Finset.Fin

/-! Literal actual visit event in source Lemma9 and exact
subset-counting of decreasing correction chains. A path visits a
specified older index iff one of the finitely many intermediate
-subset chains is reached. Summing true weighted path masses
requires no independence. Physical radius ratios telescope to the
literal b₀(65537ρ)^(k−ℓ), not a larger combinatorial coefficient.
Source-only until kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

def renewalVisits {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(i:Fin (n+1)):Set (RenewalExperiment n):=
  {v|∃P:List (Fin (n+1)),renewalActualChain (B:=B) a κ C x₀ v (Fin.last n::(P++[i]))}

def renewalVisitSubsets {n:ℕ}(i:Fin (n+1)):Finset (Finset (Fin (n+1))):=
  (Finset.Ioo i (Fin.last n)).powerset

def renewalVisitList {n:ℕ}(J:Finset (Fin (n+1))):List (Fin (n+1)):=
  J.sort (· ≥ ·)

theorem renewal_visit_descending {n:ℕ}(i:Fin (n+1))(hi:i<Fin.last n)
    (J:Finset (Fin (n+1)))(hJ:J∈renewalVisitSubsets i):
    (Fin.last n::(renewalVisitList J++[i])).Pairwise (fun a b=>b<a):=by
  have hSub:J⊆Finset.Ioo i (Fin.last n):=Finset.mem_powerset.mp hJ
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

/-- Every real reached intermediate chain determines exactly a
subset of the intervening older levels, and its order is forced. -/
theorem renewal_visit_enumeration {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(i:Fin (n+1))(v:RenewalExperiment n):
    v∈renewalVisits (B:=B) a κ C x₀ i↔
      ∃J∈renewalVisitSubsets i,
        renewalActualChain (B:=B) a κ C x₀ v (Fin.last n::(renewalVisitList J++[i])):=by
  constructor
  · rintro ⟨P,hP⟩
    let J:=P.toFinset
    have hD:=renewalActualChain_descending a κ C x₀ v _ hP
    have hTail:=(List.pairwise_cons.mp hD).2
    have hPP:=(List.pairwise_append.mp hTail).1
    have hSub:J⊆Finset.Ioo i (Fin.last n):=by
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

theorem renewalVisits_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1)):
    MeasurableSet (renewalVisits (B:=B) a κ C x₀ i):=by
  have he:renewalVisits (B:=B) a κ C x₀ i=
      ⋃J∈renewalVisitSubsets i,
        {v|renewalActualChain (B:=B) a κ C x₀ v (Fin.last n::(renewalVisitList J++[i]))}:=by
      ext v;rw [renewal_visit_enumeration];simp
  rw [he]
  exact MeasurableSet.biUnion (renewalVisitSubsets i).finite_toSet.countable
    (fun J _=>renewalActualChain_measurable hB ha κ hC x₀ _)

theorem renewalVisit_weight_le_sum {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(i:Fin (n+1))(f:RenewalIncomingParam n→ℝ≥0∞)
    (v:RenewalExperiment n):
    (renewalVisits (B:=B) a κ C x₀ i).indicator (fun v=>f (renewalExperimentParam v)) v≤
      ∑J∈renewalVisitSubsets i,renewalActualChainWeight (B:=B) a κ C x₀ f
          (Fin.last n::(renewalVisitList J++[i])) v:=by
  by_cases h:v∈renewalVisits (B:=B) a κ C x₀ i
  · obtain ⟨J,hJ,hChain⟩:=(renewal_visit_enumeration a κ C x₀ i v (B:=B)).mp h
    rw [indicator_of_mem h]
    have hEq:renewalActualChainWeight (B:=B) a κ C x₀ f
          (Fin.last n::(renewalVisitList J++[i])) v=f (renewalExperimentParam v):=
          indicator_of_mem (show v∈{v|renewalActualChain (B:=B) a κ C x₀ v
            (Fin.last n::(renewalVisitList J++[i]))} from hChain) _
    rw [←hEq]
    have hNonneg:∀J∈renewalVisitSubsets i,
      0≤renewalActualChainWeight (B:=B) a κ C x₀ f
        (Fin.last n::(renewalVisitList J++[i])) v:=fun _ _=>bot_le
    exact Finset.single_le_sum hNonneg hJ
  · rw [indicator_of_notMem h]
    exact bot_le

/-- Exact real binomial mass factor. -/
theorem renewalVisit_power_sum {n:ℕ}(i:Fin (n+1))(c:ℝ):
    (∑J∈renewalVisitSubsets i,c^(renewalVisitList J).length)=
      (1+c)^(n-i.val-1):=by
  simp only [renewalVisitSubsets,renewalVisitList,Finset.length_sort]
  rw [Finset.sum_powerset_apply_card]
  rw [show (Finset.Ioo i (Fin.last n)).card=n-i.val-1 by simp [Fin.card_Ioo]]
  rw [show (1+c:ℝ)=c+1 by ring,add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  simp [one_pow,nsmul_eq_mul,mul_comm]

theorem renewalVisit_PhysicalRatio {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a){i n:ℕ}(hi:i ≤ n):
    √(renewalListScale B a n)/√(renewalListScale B a i)=
      (√((B:ℝ)⁻¹))^(n-i):=by
  have he:renewalListScale B a n=renewalListScale B a i*((B:ℝ)⁻¹)^(n-i):=by
    unfold renewalListScale anchorRad
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le hi]
  have hR:=renewalListScale_pos hB ha i
  have hs:∀q:ℕ,√(((B:ℝ)⁻¹)^q)=(√((B:ℝ)⁻¹))^q:=by
    intro q
    induction q with
    | zero=>simp
    | succ q ih=>rw [pow_succ,Real.sqrt_mul (by positivity:0≤((B:ℝ)⁻¹)^q),ih,pow_succ]
  rw [he,Real.sqrt_mul hR.le,hs]
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hR).ne' 

/-- Actual L1 visit bound, exactly source Lemma9 for the finite
physical clock list from index 0 to n. Replace by a relabelled
contiguous list to get arbitrary absolute indices. The new level
has genuine independent law; all older closed at original contact;
joint time density and conditional location are adapted to their
actual common accepted-clock history. -/
theorem renewalActualVisit_L1_bound {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    (hκInd:renewalNewestIndependent (fun v=>κ v))
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (w₀:RenewalPhase)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hfInd:renewalNewestIndependent f)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale (2*K) a i.val) (w i)→ f (w,t)=0)
    (i:Fin (n+1))(hi:i<Fin.last n):
    (∫⁻v,(renewalVisits (B:=2*K) a κ C x₀ i).indicator
      (fun v=>f (renewalExperimentParam v)) v∂renewalExperimentLaw n)≤
    ENNReal.ofReal ((3/(27*65537):ℝ)*(65537*√(((2*K:ℕ):ℝ)⁻¹))^(n-i.val))*
      ∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n:=by
  have hB:0<2*K:=by omega
  let W:=∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n
  let Jset:=renewalVisitSubsets i
  let g (J:Finset (Fin (n+1))):RenewalExperiment n→ℝ≥0∞:=
    renewalActualChainWeight (B:=2*K) a κ C x₀ f (Fin.last n::(renewalVisitList J++[i]))
  let R:=√(renewalListScale (2*K) a n)
  let S:=√(renewalListScale (2*K) a i.val)
  let c (J:Finset (Fin (n+1))):ℝ:=3*(65536:ℝ)^(renewalVisitList J).length*R/S
  have hc:∀J,0 ≤ c J:=by intro J;unfold c R S;positivity
  have hg:∀J,Measurable (g J):=fun J=>
    (hf.comp (renewalExperimentParam_measurable n)).indicator
      (renewalActualChain_measurable hB ha κ hC.isClosed x₀ _)
  have hSum:(∫⁻v,∑J∈Jset,g J v∂renewalExperimentLaw n)=
      ∑J∈Jset,∫⁻v,g J v∂renewalExperimentLaw n:=by
    rw [lintegral_finsetSum' _ (fun J _=>(hg J).aemeasurable)]
  have hBound:∀J∈Jset,(∫⁻v,g J v∂renewalExperimentLaw n)≤(ENNReal.ofReal (c J)/27)*W:=by
    intro J hJ
    exact renewalActualChainMass_bound hK ha κ hκ hκInd hC hCn hx₀ w₀
      f hf hfPast hfInd hOlder (renewalVisitList J) i (renewal_visit_descending i hi J hJ)
  have hReal:(∑J∈Jset,c J)=(3*R/S)*(65537:ℝ)^(n-i.val-1):=by
    unfold c Jset
    have hSum:=renewalVisit_power_sum i (65536:ℝ)
    rw [show (fun J:Finset (Fin (n+1))=>3*(65536:ℝ)^(renewalVisitList J).length*R/S)=
      (fun J=>(3*R/S)*(65536:ℝ)^(renewalVisitList J).length) from funext (fun J=>by ring)]
    rw [←Finset.mul_sum,hSum,show (1+65536:ℝ)=65537 by norm_num]
  have hRatio:R/S=(√(((2*K:ℕ):ℝ)⁻¹))^(n-i.val):=
    renewalVisit_PhysicalRatio hB ha hi.le
  let ρ:=√(((2*K:ℕ):ℝ)⁻¹)
  have hCoeff:(∑J∈Jset,c J)/27=(3/(27*65537):ℝ)*(65537*ρ)^(n-i.val):=by
    rw [hReal,show 3*R/S=3*(R/S) by ring,hRatio]
    change 3*ρ^(n-i.val)*65537^(n-i.val-1)/27=_
    have he:n-i.val=(n-i.val-1)+1:=by omega
    rw [mul_pow]
    rw [show (65537:ℝ)^(n-i.val)=65537^(n-i.val-1)*65537 from by
      nth_rw 1 [he];rw [pow_succ]]
    ring
  calc
    _≤∫⁻v,∑J∈Jset,g J v∂renewalExperimentLaw n:=
      lintegral_mono (renewalVisit_weight_le_sum a κ C x₀ i f)
    _=∑J∈Jset,∫⁻v,g J v∂renewalExperimentLaw n:=hSum
    _≤∑J∈Jset,(ENNReal.ofReal (c J)/27)*W:=Finset.sum_le_sum hBound
    _=((∑J∈Jset,ENNReal.ofReal (c J))/27)*W:=by
      simp only [div_eq_mul_inv,Finset.sum_mul]
    _=_:=by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun J _=>hc J),
        show (27:ℝ≥0∞)=ENNReal.ofReal (27:ℝ) by norm_num,
        ←ENNReal.ofReal_div_of_pos (by norm_num:0<(27:ℝ)),hCoeff]

end Caloric.Actual
