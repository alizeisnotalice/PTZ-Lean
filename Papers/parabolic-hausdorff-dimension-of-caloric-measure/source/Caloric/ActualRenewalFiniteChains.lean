import Caloric.ActualRenewalFirstChoice
import Caloric.ActualRenewalNextChoice
import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum

/-! Exact finite decreasing-choice combinatorics. In the actual
source relation each selected choice is the smallest older open
index, so outgoing edge is unique and decreases strictly. A
reached visit is equivalent to an actual chain prefix from newest
to that index; the only possible intermediate sequence is the
descending sort of a subset of the intervening index interval.
This gives literal binomial coefficient, not a crude count of
possible histories. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BigOperators Classical
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 750000

/-- At a fixed actual physical contact the smallest open older
index, if it exists, is unique. -/
theorem renewalChoosesOlder_unique {n:ℕ}(r:Fin n→ℝ)(w:RenewalFamily n)
    (s:ℝ)(m:ℕ){i j:Fin n}
    (hi:renewalChoosesOlder r w s m i)(hj:renewalChoosesOlder r w s m j):i=j:=by
  rcases lt_trichotomy i.val j.val with hij|hij|hji
  · exact (hj.2.2 i hij hi.2.1).elim
  · exact Fin.ext hij
  · exact (hi.2.2 j hji hj.2.1).elim

def renewalActualStep {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(v:RenewalExperiment n)(m i:Fin (n+1)):Prop:=
  renewalChoosesOlder (fun j=>renewalListScale B a j.val) v.1
    (v.2.1+(renewalExperimentElapsed B a κ C x₀ m.val v).toReal) m.val i

theorem renewalActualStep_decreases {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(v:RenewalExperiment n){m i:Fin (n+1)}
    (h:renewalActualStep (B:=B) a κ C x₀ v m i):i<m:=h.1

theorem renewalActualStep_unique {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(v:RenewalExperiment n){m i j:Fin (n+1)}
    (hi:renewalActualStep (B:=B) a κ C x₀ v m i)
    (hj:renewalActualStep (B:=B) a κ C x₀ v m j):i=j:=
  renewalChoosesOlder_unique _ _ _ _ hi hj

/-- Actual reached-index chain is a deterministic descending path
in the finite level set. It encodes the same first-contact path,
not independently re-sampled candidate times. -/
def renewalActualChain {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(v:RenewalExperiment n)(L:List (Fin (n+1))):Prop:=
  L.IsChain (renewalActualStep (B:=B) a κ C x₀ v)

theorem renewalActualChain_descending {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(v:RenewalExperiment n)(L:List (Fin (n+1)))
    (h:renewalActualChain (B:=B) a κ C x₀ v L):
    L.Pairwise (fun m i=>i<m):=by
  have h' : L.IsChain (fun m i=>i<m):=
    h.imp (fun _ _=>renewalActualStep_decreases a κ C x₀ v)
  exact List.isChain_iff_pairwise.mp h'

theorem renewalActualChain_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(L:List (Fin (n+1))):
    MeasurableSet {v|renewalActualChain (B:=B) a κ C x₀ v L}:=by
  induction L using List.twoStepInduction with
  | nil=>simp [renewalActualChain]
  | singleton m=>simp [renewalActualChain]
  | cons_cons m i l ih₁ ih₂=>
    let F:RenewalExperiment n→RenewalFamily (n+1)×ℝ:=fun v=>
      (v.1,v.2.1+(renewalExperimentElapsed B a κ C x₀ m.val v).toReal)
    have hF:Measurable F:=measurable_fst.prodMk (measurable_snd.fst.add
      (ENNReal.measurable_toReal.comp (renewalExperimentElapsed_measurable hB ha κ hC x₀ m.val)))
    have hStep:MeasurableSet {v|renewalActualStep (B:=B) a κ C x₀ v m i}:=
      hF (renewalChoosesOlder_measurable (fun j=>renewalListScale B a j.val) m.val i)
    have he:{v:RenewalExperiment n|renewalActualChain (B:=B) a κ C x₀ v (m::i::l)}=
      {v|renewalActualStep (B:=B) a κ C x₀ v m i}∩
       {v|renewalActualChain (B:=B) a κ C x₀ v (i::l)}:=by
      ext v;simp [renewalActualChain,List.isChain_cons_cons]
    rw [he]
    exact hStep.inter (ih₂ i)

/-- General deterministic strictly decreasing relation has at most
one finite path with fixed initial and final points.
This is the disjointness needed to sum actual prefix probabilities
if using the visit recurrence, rather than assuming independent
paths. -/
theorem renewal_descending_chain_unique {α:Type*}[LinearOrder α](R:α→α→ Prop)
    (hDec:∀a b,R a b→ b<a)(hUnique:∀a b c,R a b→ R a c→ b=c):
    ∀L L':List α,∀s t:α,
      (s::L).IsChain R→(s::L').IsChain R→
      (s::L).getLast?=some t→(s::L').getLast?=some t→ L=L':=by
  intro L
  induction L with
  | nil=>
    intro L' s t h h' ht ht'
    cases L' with
    | nil=>rfl
    | cons y ys=>
      have hp:(s::y::ys).Pairwise (fun a b=>b<a):=
        List.isChain_iff_pairwise.mp (h'.imp hDec)
      have hs:t=s:=by simpa using ht.symm
      have hm:t∈y::ys:=by
        have hLast:(y::ys).getLast?=some t:=by simpa using ht'
        exact List.mem_of_getLast? hLast
      exact (lt_irrefl s (hs▸(List.pairwise_cons.mp hp).1 t hm)).elim
  | cons y ys ih=>
    intro L' s t h h' ht ht'
    cases L' with
    | nil=>
      have hp:(s::y::ys).Pairwise (fun a b=>b<a):=
        List.isChain_iff_pairwise.mp (h.imp hDec)
      have hs:t=s:=by simpa using ht'.symm
      have hm:t∈y::ys:=by
        have hLast:(y::ys).getLast?=some t:=by simpa using ht
        exact List.mem_of_getLast? hLast
      exact (lt_irrefl s (hs▸(List.pairwise_cons.mp hp).1 t hm)).elim
    | cons y' ys'=>
      have h1:=List.isChain_cons_cons.mp h
      have h2:=List.isChain_cons_cons.mp h'
      have he:y=y':=hUnique s y y' h1.1 h2.1
      subst y'
      have ht1:(y::ys).getLast?=some t:=by simpa using ht
      have ht2:(y::ys').getLast?=some t:=by simpa using ht'
      have hTail:=ih ys' y t h1.2 h2.2 ht1 ht2
      simp [hTail]

def renewalIntermediate (n i:ℕ):Finset ℕ:=Finset.Ioo i n

/-- Exact power sum over all intermediate subsets. This recovers
the manuscript's (1+65536)^(k−ell−1) with no spurious N-factor. -/
theorem renewal_chain_subset_weight (n i:ℕ)(c:ℝ):
    (∑J∈(renewalIntermediate n i).powerset,c^J.card)=
      (1+c)^(n-i-1):=by
  rw [Finset.sum_powerset_apply_card]
  rw [show (renewalIntermediate n i).card=n-i-1 by
    simp [renewalIntermediate,Nat.card_Ioo]]
  rw [show (1+c:ℝ)=c+1 by ring,add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  simp [one_pow,nsmul_eq_mul,mul_comm]

end Caloric.Actual
